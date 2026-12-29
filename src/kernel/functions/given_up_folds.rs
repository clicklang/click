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

/// The allocations that `folds` own, in one of the cases their definitions
/// leave open, except at null, read at `state`: at a parameter of the fold, or
/// at a pointer in a cell it owns, such as `b->cell`. A resource a fold owns is
/// read as part of it. A family is not opened again below itself for what its
/// cells hold. The work is the clauses of the definitions read, each once for a
/// fold and its arguments.
pub(in crate::kernel) fn blocks_of_folds<'a>(
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Pointer, AllocationSize)> {
    let mut blocks = Vec::new();
    for fact in folds.into_iter().filter(|fact| fact.is_own()) {
        let (name, arguments, instance) = match fact.resource() {
            Resource::Composite { name, arguments } => (name.as_str(), arguments, None),
            Resource::Instance(instance) => (instance.name(), instance.arguments(), Some(instance)),
            _ => continue,
        };
        if !composite_definition(definitions, name)
            .is_some_and(CompositeResourceDefinition::may_own_allocation)
        {
            continue;
        }
        let arguments: Vec<_> = arguments
            .iter()
            .map(|argument| argument.as_program_value().cloned())
            .collect();
        let arms = instance
            .and_then(|instance| matched_fold(instance, definitions, assumptions))
            .map(|(_, arms)| arms);
        let inside = Some(PersistentMap::default());
        let mut pending = vec![(name, arguments, arms, inside.clone())];
        if instance.is_some() {
            let (owned, matched) = instance_body_and_matched_children(
                fact,
                definitions,
                state,
                assumptions,
                None,
                &mut None,
            );
            for child in &matched {
                if let Resource::Instance(child) = child.resource()
                    && let Some(definition) = composite_definition(definitions, child.name())
                {
                    let arguments = child
                        .arguments()
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    let arms = matched_fold(child, definitions, assumptions).map(|(_, arms)| arms);
                    pending.push((definition.name(), arguments, arms, inside.clone()));
                }
            }
            for owned in owned {
                if let Some((pointer, bytes)) = owned.allocation_size() {
                    blocks.push((pointer.clone(), bytes));
                } else if let Resource::Composite { name, arguments } = owned.resource()
                    && owned.is_own()
                    && let Some(definition) = composite_definition(definitions, name)
                {
                    let arguments = arguments
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    pending.push((definition.name(), arguments, None, inside.clone()));
                }
            }
        }
        let mut read = BTreeSet::new();
        while let Some((name, arguments, arms, mut inside)) = pending.pop() {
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
/// fold's parameters, the arms it may be in if they are known, and the families
/// around it if what its cells hold is to be read.
type OwnedFold<'a> = (
    &'a str,
    Vec<Option<ProgramValue>>,
    Option<Vec<&'a ResourceMatchArm>>,
    Option<PersistentMap<&'a str, ()>>,
);

/// `state` with the parameters of a fold bound to its arguments.
fn at_arguments(
    definition: &CompositeResourceDefinition,
    values: &[Option<ProgramValue>],
    state: &ExecutionState,
) -> ExecutionState {
    let mut evaluation = ExecutionState::at_state(state);
    for (parameter, value) in definition.parameters.iter().zip(values) {
        if let Some(value) = value {
            evaluation.locals.set_typed(
                parameter.binding_name().clone(),
                value.clone(),
                parameter.program_type(),
            );
        }
    }
    evaluation
}

/// Allocations filed by the class of their address, so that asking whether a
/// block is one of them does not read them all.
pub(in crate::kernel) struct AllocationsByAddress(BTreeMap<u64, Vec<(Pointer, AllocationSize)>>);

impl AllocationsByAddress {
    pub(in crate::kernel) fn new(
        allocations: impl IntoIterator<Item = (Pointer, AllocationSize)>,
        assumptions: &PureFactContext,
    ) -> Self {
        let mut filed = BTreeMap::<_, Vec<_>>::new();
        for allocation in allocations {
            let class = assumptions.address_class(allocation.0.address());
            filed.entry(class).or_default().push(allocation);
        }
        Self(filed)
    }

    /// Whether one of them is known to be the allocation at `pointer`.
    pub(in crate::kernel) fn contain(
        &self,
        pointer: &Address,
        size: &AllocationSize,
        assumptions: &PureFactContext,
    ) -> bool {
        let same_address = self.0.get(&assumptions.address_class(pointer));
        same_address.into_iter().flatten().any(|(filed, bytes)| {
            crate::instrumentation::record_deterministic_work(1);
            matches!(
                allocation_continuity(filed.address(), bytes, pointer, size, assumptions),
                AllocationContinuity::Same
            )
        })
    }
}

/// The allocations of a fold that has one case and owns no other fold: all the
/// allocations it owns. `None` for any other fold.
fn allocations_of_plain_fold(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<(Pointer, AllocationSize)>> {
    let (name, arguments) = match fact.resource() {
        Resource::Composite { name, arguments } => (name.as_str(), arguments),
        Resource::Instance(instance) => (instance.name(), instance.arguments()),
        _ => return None,
    };
    let definition = composite_definition(definitions, name)?;
    if definition.matched.is_some()
        || definition.condition.is_some()
        || !definition.children.is_empty()
    {
        return None;
    }
    let values: Vec<_> = arguments
        .iter()
        .map(|argument| argument.as_program_value().cloned())
        .collect();
    let evaluation = at_arguments(definition, &values, state);
    let mut allocations = Vec::new();
    for clause in &definition.contains {
        crate::instrumentation::record_deterministic_work(1);
        match clause.term() {
            ResourceTerm::Memory(_) => {}
            ResourceTerm::Token { name, .. } if name == ResourceFact::ALLOCATION_RESOURCE_NAME => {
                let mut budget = ExecutionBudget::beside_live_state();
                let token =
                    evaluate_function_resource_spec(&evaluation, clause, assumptions, &mut budget)
                        .ok()?
                        .ok()?;
                let (pointer, bytes) = token.allocation_size()?;
                allocations.push((pointer.clone(), bytes));
            }
            _ => return None,
        }
    }
    Some(allocations)
}

/// The allocations in `given_up` that are owned in every case, on their own or
/// by a fold with one case, read at `state`.
pub(in crate::kernel) fn allocations_given_up<'a>(
    given_up: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Pointer, AllocationSize)> {
    let owned = given_up.into_iter().filter(|fact| fact.is_own());
    owned
        .flat_map(|fact| match fact.allocation_size() {
            Some((pointer, bytes)) => vec![(pointer.clone(), bytes)],
            None => {
                allocations_of_plain_fold(fact, definitions, state, assumptions).unwrap_or_default()
            }
        })
        .collect()
}

/// Adds what one fold owns at its parameters: allocations to `blocks`, and
/// resources to `pending`. With `inside`, what it owns at pointers in its own
/// cells too.
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    inside: Option<PersistentMap<&'a str, ()>>,
    (state, assumptions): (&ExecutionState, &PureFactContext),
    blocks: &mut Vec<(Pointer, AllocationSize)>,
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
    // The fold is held, so what its clauses need was shown when it was made.
    let assumptions = &assumptions
        .clone()
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    let mut evaluation = at_arguments(definition, &values, state);
    // A fold whose condition is known to be false owns nothing.
    if definition.condition.as_ref().is_some_and(|condition| {
        let mut budget = ExecutionBudget::beside_live_state();
        evaluate_guarded_contract_condition(condition, &evaluation, assumptions, &mut budget)
            == Some(false)
    }) {
        return;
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
    // A clause's argument, without what it needs, such as that `n * 8` is in
    // range: only the code that made the fold need know that.
    let value = |argument: &SpecExpression| {
        let mut budget = ExecutionBudget::beside_live_state();
        let paths = crate::kernel::spec::evaluate_resource_child_argument_paths(
            &evaluation,
            argument,
            assumptions,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut budget,
        )
        .ok()?;
        let mut values = paths.into_iter().filter_map(|path| match path.outcome {
            ExpressionOutcome::Value(value) => Some(value.native().into_owned()),
            _ => None,
        });
        values.next().filter(|_| values.next().is_none())
    };
    let read = |arguments: &[SpecExpression]| -> Vec<_> {
        passed(arguments)
            .into_iter()
            .zip(arguments)
            .map(|(passed, argument)| {
                passed.or_else(|| inside.as_ref().and_then(|_| value(argument)))
            })
            .collect()
    };
    for child in &definition.children {
        crate::instrumentation::record_deterministic_work(1);
        let arguments = read(&child.arguments);
        pending.push((&child.resource, arguments, None, inside.clone()));
    }
    for child in arms.iter().flat_map(|arm| &arm.children) {
        crate::instrumentation::record_deterministic_work(1);
        let arguments = passed(&child.arguments);
        pending.push((&child.resource, arguments, None, inside.clone()));
    }
    let in_arms = arms.iter().flat_map(|arm| &arm.contains);
    for clause in definition.contains.iter().chain(in_arms) {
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
            } => pending.push((name, read(arguments), None, inside.clone())),
            ResourceTerm::Token {
                name, arguments, ..
            } if name == ResourceFact::ALLOCATION_RESOURCE_NAME
                && (inside.is_some() || arguments.first().and_then(position).is_some()) =>
            {
                let [pointer, bytes] = arguments.as_slice() else {
                    continue;
                };
                if let Some(ProgramValue::Pointer(pointer)) = value(pointer)
                    && let Some(bytes) = value(bytes)
                        .and_then(|bytes| AllocationSize::from_value(ExecutionValue::Native(bytes)))
                    && pointer.address() != &Address::null()
                    && !pointers_proven_equal_for_memory_resolution(
                        pointer.address(),
                        &Address::null(),
                        assumptions,
                    )
                {
                    blocks.push((pointer, bytes));
                }
            }
            _ => {}
        }
    }
}

/// Whether every block a fold owns is a definite allocation at a parameter of
/// its definition, with no case to choose and no resource inside. A call that
/// takes such a fold frees those blocks, so they need no record. The work is the
/// clauses of the definition.
pub(in crate::kernel) fn owns_only_definite_blocks(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    let name = match fact.resource() {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return false,
    };
    let at_a_parameter = |definition: &CompositeResourceDefinition,
                          argument: Option<&SpecExpression>| {
        matches!(
            argument,
            Some(SpecExpression::ProgramExpression(ProgramExpression::Variable(name)))
                if definition.parameters.iter().any(|parameter| parameter.binding_name() == name)
        )
    };
    composite_definition(definitions, name).is_some_and(|definition| {
        definition.matched.is_none()
            && definition.condition.is_none()
            && definition.children.is_empty()
            && definition.contains.iter().all(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                match clause.term() {
                    ResourceTerm::Memory(_) => true,
                    ResourceTerm::Token {
                        name, arguments, ..
                    } => {
                        name != ResourceFact::ALLOCATION_RESOURCE_NAME
                            || at_a_parameter(definition, arguments.first())
                    }
                    _ => false,
                }
            })
    })
}

/// The folds a call was `lent`, and those it `consumed` and `returned` at the
/// same arguments, which is as good as lent. One lookup for each fold.
pub(in crate::kernel) fn folds_given_back<'a>(
    lent: impl IntoIterator<Item = &'a ResourceFact>,
    consumed: impl IntoIterator<Item = &'a ResourceFact>,
    returned: impl IntoIterator<Item = &'a ResourceFact>,
) -> Vec<&'a ResourceFact> {
    let fold = |fact: &'a ResourceFact| match fact.resource() {
        Resource::Instance(instance) => Some((instance.name(), instance.arguments())),
        Resource::Composite { name, arguments } => Some((name.as_str(), arguments)),
        _ => None,
    };
    let returned: BTreeSet<_> = returned.into_iter().filter_map(fold).collect();
    let consumed = consumed.into_iter().filter(|fact| {
        crate::instrumentation::record_deterministic_work(1);
        fold(fact).is_some_and(|fold| returned.contains(&fold))
    });
    lent.into_iter().chain(consumed).collect()
}

/// Those of `blocks` that nothing in `held` could own. An allocation could own
/// a block it is not proven apart from, unless
/// - it was held `before` too, beside the fold that owned the block,
/// - the facts say that the two are different, as `ensures result != p` does, or
/// - it is one of those in `taken`, which were given up beside that fold.
///
/// A fold with one case and no fold inside it owns the allocations it names.
/// Any other fold not known to own none could own any block, so the folds are
/// asked once for all blocks.
pub(in crate::kernel) fn blocks_left_unowned<'a>(
    blocks: Vec<(Pointer, AllocationSize)>,
    taken: Vec<(Pointer, AllocationSize)>,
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
        crate::instrumentation::record_deterministic_work(1);
        if let Some((pointer, bytes)) = fact.allocation_size() {
            if !before.contains_exact_representation(fact) {
                allocations.push((pointer.clone(), bytes));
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
            let Some(named) = allocations_of_plain_fold(fact, definitions, state, assumptions)
            else {
                return Vec::new();
            };
            allocations.extend(named);
        }
    }
    let allocations: Vec<_> = allocations
        .into_iter()
        .map(|(pointer, size)| (pointer, size, std::cell::OnceCell::new()))
        .collect();
    let unfiled = std::cell::RefCell::new(taken);
    let taken = std::cell::OnceCell::new();
    blocks
        .into_iter()
        .filter(|block| {
            allocations.iter().all(|(pointer, size, was_taken)| {
                // The two lookups come first: the other questions read what is
                // known or held beside the block.
                allocations_stated_apart(&block.0, pointer, assumptions)
                    || *was_taken.get_or_init(|| {
                        taken
                            .get_or_init(|| AllocationsByAddress::new(unfiled.take(), assumptions))
                            .contain(pointer.address(), size, assumptions)
                    })
                    || allocations_known_apart(&block.0, pointer, assumptions)
                    || {
                        crate::instrumentation::record_deterministic_work(1);
                        let (block, bytes) = block;
                        matches!(
                            allocation_continuity(
                                block.address(),
                                bytes,
                                pointer.address(),
                                size,
                                assumptions,
                            ),
                            AllocationContinuity::Distinct
                        )
                    }
            })
        })
        .map(|(block, bytes)| (block.address().clone(), bytes))
        .collect()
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
                instance_body_with_children(
                    fact,
                    definitions,
                    state,
                    &assumptions,
                    None,
                    &mut None,
                )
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
    let in_folds = blocks_of_folds(folds, definitions, state, assumptions);
    let tokens = tokens.iter().filter_map(|fact| fact.allocation_size());
    in_folds
        .into_iter()
        .map(|(block, _)| block.address().clone())
        .chain(tokens.map(|(pointer, _)| pointer.address().clone()))
        .collect()
}

/// Those of `blocks` that `held` does not show to be owned still: no allocation
/// and no fold owns a block at a pointer the path proves equal. One lookup for
/// each block and each clause of the folds read.
pub(in crate::kernel) fn blocks_not_shown_held<'a>(
    blocks: Vec<(Pointer, AllocationSize)>,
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
        .map(|(block, _)| register(block.address()))
        .collect::<Vec<_>>()
        .into_iter();
    let owned: BTreeSet<_> = owned
        .into_iter()
        .map(|address| graph.address_class(address))
        .collect();
    blocks
        .into_iter()
        .filter(|_| {
            asked
                .next()
                .is_some_and(|address| !owned.contains(&graph.address_class(address)))
        })
        .map(|(block, bytes)| (block.address().clone(), bytes))
        .collect()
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
