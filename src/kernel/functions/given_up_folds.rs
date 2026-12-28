//! The blocks a fold can own at its own arguments.
//!
//! A fold whose case is not known has no definite allocation to free, so a call
//! or loop that gives it up records the block a case would own as possibly
//! freed. The record only refuses uses of pointers into the block.

use super::*;

/// What a matched fold may be: its definition and the arms its model leaves,
/// one of them when `assumptions` decide it.
fn matched_fold<'a>(
    instance: &ResourceInstance,
    definitions: &'a [CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Option<(&'a CompositeResourceDefinition, Vec<&'a ResourceMatchArm>)> {
    let definition = composite_definition(definitions, instance.name())?;
    let matched = definition.matched.as_ref()?;
    if !definition.may_own_allocation() {
        return None;
    }
    let arms = match selected_instance_match_arm(instance, definition, definitions, assumptions) {
        Ok((arm, _)) => vec![arm],
        Err(_) => matched.arms.iter().collect(),
    };
    Some((definition, arms))
}

fn composite_definition<'a>(
    definitions: &'a [CompositeResourceDefinition],
    name: &str,
) -> Option<&'a CompositeResourceDefinition> {
    definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .ok()
        .map(|index| &definitions[index])
}

/// The allocations that the folds in `given_up` own at a parameter of the fold,
/// in one of the cases their definitions leave open, except at null, read at
/// `state`. One that is owned in every case is freed as a definite allocation.
/// A resource a fold owns at its own parameter is read as part of it. A block
/// reached through memory is not among them. The work is the clauses of the
/// definitions read, each once for a fold and its
/// arguments.
pub(in crate::kernel) fn blocks_of_given_up_folds<'a>(
    given_up: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    blocks_of_folds(given_up, false, definitions, state, assumptions)
}

/// [`blocks_of_given_up_folds`], with the allocations owned `in_every_case`
/// too: a loop retires no block it was given, so those need a record as well.
pub(in crate::kernel) fn blocks_of_folds<'a>(
    given_up: impl IntoIterator<Item = &'a ResourceFact>,
    in_every_case: bool,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    let mut blocks = Vec::new();
    let given_up: Vec<_> = given_up.into_iter().filter(|fact| fact.is_own()).collect();
    // TRIAL ONLY: a named fold owned at a pointer a cell holds is read as if it
    // had been given up itself.
    let mut through_cells = Vec::new();
    if std::env::var_os("TRIAL437").is_some() {
        // A block given up by its bare token is retired as a definite one.
        let read = |fact: &&&ResourceFact| in_every_case || fact.allocation_size().is_none();
        for fact in given_up.iter().filter(read) {
            blocks_through_cells(
                fact,
                definitions,
                state,
                assumptions,
                &mut blocks,
                &mut through_cells,
            );
        }
    }
    for fact in given_up.into_iter().chain(&through_cells) {
        let (name, arguments, instance) = match fact.resource() {
            Resource::Composite { name, arguments } => (name.as_str(), arguments, None),
            Resource::Instance(instance) => (instance.name(), instance.arguments(), Some(instance)),
            _ => continue,
        };
        let arguments: Vec<_> = arguments
            .iter()
            .map(|argument| argument.as_program_value().cloned())
            .collect();
        let arms = instance
            .and_then(|instance| matched_fold(instance, definitions, assumptions))
            .map(|(_, arms)| arms);
        let mut pending = vec![(name, arguments, arms, !in_every_case)];
        let mut read = BTreeSet::new();
        while let Some((name, arguments, arms, certain)) = pending.pop() {
            let Some(definition) = composite_definition(definitions, name).filter(|definition| {
                definition.may_own_allocation()
                    && arguments.iter().any(Option::is_some)
                    && read.insert((name, arguments.clone()))
            }) else {
                continue;
            };
            let arms = arms.unwrap_or_else(|| {
                let matched = definition.matched.iter();
                matched.flat_map(|matched| &matched.arms).collect()
            });
            read_fold(
                definition,
                arguments,
                arms,
                certain && definition.condition.is_none(),
                (state, assumptions),
                &mut blocks,
                &mut pending,
            );
        }
    }
    blocks
}

/// TRIAL ONLY: the allocations a plain body owns at pointers its own cells
/// hold. A resource already open on the way down is not opened again.
fn blocks_through_cells(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
    blocks: &mut Vec<(Address, AllocationSize)>,
    named: &mut Vec<ResourceFact>,
) {
    let mut pending = vec![(fact.clone(), BTreeSet::new())];
    while let Some((fact, mut inside)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if let Some((pointer, bytes)) = fact.allocation_size() {
            blocks.push((pointer.address().clone(), bytes));
            continue;
        }
        let (name, arguments) = match fact.resource() {
            Resource::Composite { name, arguments } => (name, arguments),
            Resource::Instance(instance) => {
                if composite_definition(definitions, instance.name())
                    .is_some_and(|definition| definition.matched.is_none())
                {
                    named.extend(matched_children_of_plain_bodies(
                        &fact,
                        definitions,
                        state,
                        assumptions,
                    ));
                }
                for owned in instance_body_with_children(&fact, definitions, state, assumptions) {
                    if owned.is_own() && !matches!(owned.resource(), Resource::Instance(_)) {
                        pending.push((owned, inside.clone()));
                    }
                }
                continue;
            }
            _ => continue,
        };
        let Some(definition) = composite_definition(definitions, name) else {
            continue;
        };
        if !inside.insert(name.clone()) {
            continue;
        }
        let mut evaluation = ExecutionState::at_state(state);
        for (parameter, value) in definition.parameters.iter().zip(arguments.iter()) {
            if let Some(value) = value.as_program_value() {
                evaluation.locals.set_typed(
                    parameter.binding_name().clone(),
                    value.clone(),
                    parameter.program_type(),
                );
            }
        }
        let mut body = ResourceContext::new_with_equalities(assumptions);
        for memory in [true, false] {
            for clause in &definition.contains {
                if matches!(clause.term(), ResourceTerm::Memory(_)) != memory {
                    continue;
                }
                evaluation.resources = body.clone();
                let mut budget = ExecutionBudget::beside_live_state();
                if let Ok(Ok(owned)) =
                    evaluate_function_resource_spec(&evaluation, clause, assumptions, &mut budget)
                    && owned.is_own()
                {
                    if memory {
                        body = body.unchecked_with_facts([owned]);
                    } else {
                        pending.push((owned, inside.clone()));
                    }
                }
            }
        }
    }
}

/// A resource a fold owns: its name, the arguments that are values of the
/// fold's parameters, the arms it may be in if they are known, and whether the
/// outermost fold owns it in every case.
type OwnedFold<'a> = (
    &'a str,
    Vec<Option<ProgramValue>>,
    Option<Vec<&'a ResourceMatchArm>>,
    bool,
);

/// Adds what one fold owns at its parameters: allocations to `blocks`, and
/// resources to `pending`.
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    certain: bool,
    (state, assumptions): (&ExecutionState, &PureFactContext),
    blocks: &mut Vec<(Address, AllocationSize)>,
    pending: &mut Vec<OwnedFold<'a>>,
) {
    let position = |argument: &SpecExpression| match argument {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => definition
            .parameters
            .iter()
            .position(|parameter| parameter.binding_name() == name),
        _ => None,
    };
    let passed = |arguments: &[SpecExpression]| -> Vec<_> {
        arguments
            .iter()
            .map(|argument| position(argument).and_then(|at| values.get(at)?.clone()))
            .collect()
    };
    let mut evaluation = ExecutionState::at_state(state);
    for (parameter, value) in definition.parameters.iter().zip(&values) {
        if let Some(value) = value {
            evaluation.locals.set_typed(
                parameter.binding_name().clone(),
                value.clone(),
                parameter.program_type(),
            );
        }
    }
    let children = definition.children.iter().map(|child| (child, certain));
    let in_arms = arms.iter().flat_map(|arm| &arm.children);
    for (child, certain) in children.chain(in_arms.map(|child| (child, false))) {
        crate::instrumentation::record_deterministic_work(1);
        pending.push((&child.resource, passed(&child.arguments), None, certain));
    }
    let clauses = definition.contains.iter().map(|clause| (clause, certain));
    let in_arms = arms.iter().flat_map(|arm| &arm.contains);
    for (clause, certain) in clauses.chain(in_arms.map(|clause| (clause, false))) {
        crate::instrumentation::record_deterministic_work(1);
        if clause.access() != ResourceAccessMode::Own {
            continue;
        }
        let term = match clause.term() {
            ResourceTerm::Instance { resource, .. } => resource,
            term => term,
        };
        match term {
            ResourceTerm::Composite {
                name, arguments, ..
            } => pending.push((name, passed(arguments), None, certain)),
            ResourceTerm::Token {
                name, arguments, ..
            } if !certain
                && name == ResourceFact::ALLOCATION_RESOURCE_NAME
                && arguments.first().and_then(position).is_some() =>
            {
                let mut budget = ExecutionBudget::beside_live_state();
                let Ok(Ok(token)) =
                    evaluate_function_resource_spec(&evaluation, clause, assumptions, &mut budget)
                else {
                    continue;
                };
                if let Some((pointer, bytes)) = token.allocation_size()
                    && pointer.address() != &Address::null()
                    && !pointers_proven_equal_for_memory_resolution(
                        pointer.address(),
                        &Address::null(),
                        assumptions,
                    )
                {
                    blocks.push((pointer.address().clone(), bytes));
                }
            }
            _ => {}
        }
    }
}

/// Those of `blocks` that nothing in `held` could own. An allocation could own
/// a block it is not proven apart from, unless it was held `before` too, beside
/// the fold that owned the block; a folded resource not known to own
/// none could own any of them, so the folds are asked once for all blocks.
pub(in crate::kernel) fn blocks_left_unowned<'a>(
    mut blocks: Vec<(Address, AllocationSize)>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
    before: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    let may_own = |name: &str| {
        composite_definition(definitions, name)
            .is_some_and(CompositeResourceDefinition::may_own_allocation)
    };
    let arm_may_own = |arm: &&ResourceMatchArm| {
        arm.children.iter().any(|child| may_own(&child.resource))
            || arm.contains.iter().any(|clause| match clause.term() {
                ResourceTerm::Token { name, .. } => name == ResourceFact::ALLOCATION_RESOURCE_NAME,
                ResourceTerm::Memory(_) => false,
                _ => true,
            })
    };
    let mut allocations = Vec::new();
    for fact in held.into_iter().filter(|fact| fact.is_own()) {
        if blocks.is_empty() {
            return blocks;
        }
        crate::instrumentation::record_deterministic_work(1);
        if let Some(allocation) = fact.allocation_size() {
            if !before.contains_exact_representation(fact) {
                allocations.push(allocation);
            }
            continue;
        }
        let could_own = match fact.resource() {
            Resource::Composite { name, .. } => may_own(name),
            Resource::Instance(instance) => {
                may_own(instance.name()) && {
                    // An `ensures` such as `result == 0` may show it empty.
                    let decided =
                        instance_arm_model_facts(instance, definitions, state, assumptions)
                            .into_iter()
                            .fold(assumptions.clone(), PureFactContext::assume_proposition);
                    matched_fold(instance, definitions, &decided)
                        .is_none_or(|(_, arms)| arms.iter().any(arm_may_own))
                }
            }
            _ => false,
        };
        if could_own {
            return Vec::new();
        }
    }
    blocks.retain(|(block, bytes)| {
        allocations.iter().all(|(pointer, size)| {
            crate::instrumentation::record_deterministic_work(1);
            matches!(
                allocation_continuity(block, bytes, pointer.address(), size, assumptions),
                AllocationContinuity::Distinct
            )
        })
    });
    blocks
}

/// Those of `blocks` that `held` does not show to be owned still: no allocation
/// and no fold owns a block at a pointer the path proves equal. One lookup for
/// each block and each clause of the folds read.
pub(in crate::kernel) fn blocks_not_shown_held<'a>(
    mut blocks: Vec<(Address, AllocationSize)>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    let (tokens, folds): (Vec<_>, Vec<_>) = held
        .into_iter()
        .filter(|fact| fact.is_own())
        .partition(|fact| fact.allocation_size().is_some());
    let mut owned = blocks_of_folds(folds, true, definitions, state, assumptions);
    owned.extend(tokens.iter().filter_map(|fact| {
        let (pointer, bytes) = fact.allocation_size()?;
        Some((pointer.address().clone(), bytes))
    }));
    // Registering an address may join classes, so every class is read after.
    let graph = &assumptions.equality_graph;
    let register = |(pointer, _): &(Address, AllocationSize)| {
        crate::instrumentation::record_deterministic_work(1);
        graph.register_address(pointer)
    };
    let owned: Vec<_> = owned.iter().map(register).collect();
    let mut asked = blocks.iter().map(register).collect::<Vec<_>>().into_iter();
    let owned: BTreeSet<_> = owned
        .into_iter()
        .map(|address| graph.address_class(address))
        .collect();
    blocks.retain(|_| {
        asked
            .next()
            .is_some_and(|address| !owned.contains(&graph.address_class(address)))
    });
    blocks
}

/// TRIAL ONLY: `assumptions` with the facts plain folded bodies state.
pub(in crate::kernel) fn with_fold_facts<'a>(
    mut assumptions: PureFactContext,
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
) -> PureFactContext {
    if std::env::var_os("TRIAL437").is_none() {
        return assumptions;
    }
    for fact in folds.into_iter().filter(|fact| fact.is_own()) {
        let Resource::Instance(instance) = fact.resource() else {
            continue;
        };
        let Some(definition) =
            composite_definition(definitions, instance.name()).filter(|definition| {
                definition.matched.is_none()
                    && definition.witnesses.is_empty()
                    && definition.condition.is_none()
            })
        else {
            continue;
        };
        let Ok(mut evaluation) = instance_body_evaluation(state, instance, definition) else {
            continue;
        };
        evaluation.resources = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_facts(
                instance_body_with_children(fact, definitions, state, &assumptions)
                    .into_iter()
                    .filter(|fact| matches!(fact.resource(), Resource::Memory(_))),
            );
        let mut body = assumptions
            .clone()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads();
        for range in evaluation
            .resources
            .facts()
            .iter()
            .filter_map(ResourceFact::memory_range)
        {
            body =
                body.assume_proposition(range.loadable_fact(state.memory(), state.memory_point()));
        }
        for clause in &definition.facts {
            let mut budget = ExecutionBudget::beside_live_state();
            if let Ok((records, _)) = lower_selected_resource_body_clauses(
                &evaluation,
                std::slice::from_ref(clause),
                None,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &body,
                None,
                &mut budget,
            ) {
                for record in records {
                    assumptions = assumptions.assume_proposition(record.proposition);
                }
            }
        }
    }
    assumptions
}

impl ExecutionState {
    /// Records that `blocks` may have been freed on the way to this state.
    pub(in crate::kernel) fn note_possibly_freed(
        &mut self,
        blocks: Vec<(Address, AllocationSize)>,
    ) {
        if blocks.is_empty() {
            return;
        }
        let memory = blocks
            .into_iter()
            .fold(self.memory().clone(), |memory, block| {
                memory.with_possibly_freed_allocation(block)
            });
        self.stage_memory(memory);
        self.complete_staged_memory();
    }
}
