//! The blocks a fold can own at its own arguments.
//!
//! A fold whose case is not known has no definite allocation to free, so a call
//! or loop that gives it up records the block a case would own as possibly
//! freed. The record only refuses uses of pointers into the block.

use super::*;
use crate::persistent::PersistentMap;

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
/// Blocks reached through a cell the fold owns, such as `b->cell`, are among
/// them. A family is not opened again below itself for what its cells hold.
pub(in crate::kernel) fn blocks_of_folds<'a>(
    given_up: impl IntoIterator<Item = &'a ResourceFact>,
    in_every_case: bool,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    let mut blocks = Vec::new();
    for fact in given_up.into_iter().filter(|fact| fact.is_own()) {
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
        let inside = in_every_case.then(PersistentMap::default);
        let mut pending = vec![(name, arguments, arms, !in_every_case, inside.clone())];
        if in_every_case && std::env::var_os("TRIAL437").is_some() {
            // TRIAL ONLY: a fold with cases that a body holds at a cell's pointer.
            for child in matched_children_of_plain_bodies(fact, definitions, state, assumptions) {
                if let Resource::Instance(child) = child.resource()
                    && let Some(definition) = composite_definition(definitions, child.name())
                {
                    let arguments = child
                        .arguments()
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    let arms = matched_fold(child, definitions, assumptions).map(|(_, arms)| arms);
                    pending.push((definition.name(), arguments, arms, false, inside.clone()));
                }
            }
        }
        if in_every_case && instance.is_some() {
            for owned in instance_body_with_children(fact, definitions, state, assumptions) {
                if let Some((pointer, bytes)) = owned.allocation_size() {
                    blocks.push((pointer.address().clone(), bytes));
                } else if let Resource::Composite { name, arguments } = owned.resource()
                    && owned.is_own()
                    && let Some(definition) = composite_definition(definitions, name)
                {
                    let arguments = arguments
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    pending.push((definition.name(), arguments, None, false, inside.clone()));
                }
            }
        }
        let mut read = BTreeSet::new();
        while let Some((name, arguments, arms, certain, mut inside)) = pending.pop() {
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
            if let Some(families) = &mut inside {
                if families.contains_key(name) {
                    inside = None;
                } else {
                    families.insert(name, ());
                }
            }
            read_fold(
                definition,
                arguments,
                arms,
                certain && definition.condition.is_none(),
                inside,
                (state, assumptions),
                &mut blocks,
                &mut pending,
            );
        }
    }
    blocks
}

/// A resource a fold owns: its name, the arguments that are values of the
/// fold's parameters, the arms it may be in if they are known, whether the
/// outermost fold owns it in every case, and the families around it if what its
/// cells hold is to be read.
type OwnedFold<'a> = (
    &'a str,
    Vec<Option<ProgramValue>>,
    Option<Vec<&'a ResourceMatchArm>>,
    bool,
    Option<PersistentMap<&'a str, ()>>,
);

/// Adds what one fold owns at its parameters: allocations to `blocks`, and
/// resources to `pending`. With `inside`, what it owns at pointers in its own
/// cells too.
#[allow(clippy::too_many_arguments)]
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    certain: bool,
    inside: Option<PersistentMap<&'a str, ()>>,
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
        let arguments = passed(&child.arguments);
        pending.push((&child.resource, arguments, None, certain, inside.clone()));
    }
    if inside.is_some() {
        // The cells the clauses below may read a pointer from.
        let in_arms = arms.iter().flat_map(|arm| &arm.contains);
        for clause in definition.contains.iter().chain(in_arms) {
            crate::instrumentation::record_deterministic_work(1);
            if matches!(clause.term(), ResourceTerm::Memory(_))
                && let Ok(Ok(cells)) = evaluate_function_resource_spec(
                    &evaluation,
                    clause,
                    assumptions,
                    &mut ExecutionBudget::beside_live_state(),
                )
            {
                evaluation.resources = evaluation.resources.unchecked_with_facts([cells]);
            }
        }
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
            } => {
                let mut values = passed(arguments);
                if inside.is_some()
                    && values.iter().any(Option::is_none)
                    && let Ok(Ok(owned)) = evaluate_function_resource_spec(
                        &evaluation,
                        clause,
                        assumptions,
                        &mut ExecutionBudget::beside_live_state(),
                    )
                    && let Resource::Composite { arguments, .. } = owned.resource()
                {
                    values = arguments
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                }
                pending.push((name, values, None, certain, inside.clone()));
            }
            ResourceTerm::Token {
                name, arguments, ..
            } if !certain
                && name == ResourceFact::ALLOCATION_RESOURCE_NAME
                && (inside.is_some() || arguments.first().and_then(position).is_some()) =>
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

/// `assumptions` with the facts that the bodies of `folds` state at `state`,
/// for bodies with no case, witness or condition to choose. They say which
/// pointer a cell holds. The work is the clauses of the definitions read.
pub(in crate::kernel) fn with_fold_facts<'a>(
    mut assumptions: PureFactContext,
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
) -> PureFactContext {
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

/// The starts of the blocks `held` owns, by an allocation or a fold.
pub(in crate::kernel) fn blocks_held<'a>(
    held: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let (tokens, folds): (Vec<_>, Vec<_>) = held
        .into_iter()
        .filter(|fact| fact.is_own())
        .partition(|fact| fact.allocation_size().is_some());
    let in_folds = blocks_of_folds(folds, true, definitions, state, assumptions);
    let tokens = tokens.iter().filter_map(|fact| fact.allocation_size());
    in_folds
        .into_iter()
        .map(|(block, _)| block)
        .chain(tokens.map(|(pointer, _)| pointer.address().clone()))
        .collect()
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
    let owned = blocks_held(held, definitions, state, assumptions);
    // Registering an address may join classes, so every class is read after.
    let graph = &assumptions.equality_graph;
    let register = |pointer: &Address| {
        crate::instrumentation::record_deterministic_work(1);
        graph.register_address(pointer)
    };
    let owned: Vec<_> = owned.iter().map(register).collect();
    let mut asked = blocks
        .iter()
        .map(|(block, _)| register(block))
        .collect::<Vec<_>>()
        .into_iter();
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
