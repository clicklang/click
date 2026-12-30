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
) -> Vec<(Pointer, AllocationSize)> {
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
        let mut pending = vec![(name, arguments, arms, true)];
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

/// A resource a fold owns: its name, the arguments that are values of the
/// fold's parameters, the arms it may be in if they are known, and whether the
/// outermost fold owns it in every case.
type OwnedFold<'a> = (
    &'a str,
    Vec<Option<ProgramValue>>,
    Option<Vec<&'a ResourceMatchArm>>,
    bool,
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

/// The allocations of a fold that has one case and owns no other resource: all
/// the allocations it owns. `None` for any other fold.
fn allocations_of_plain_fold(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<(Pointer, AllocationSize)>> {
    let name = match fact.resource() {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return None,
    };
    let definition = composite_definition(definitions, name)?;
    if definition.matched.is_some() || definition.condition.is_some() {
        return None;
    }
    allocations_a_fold_could_own(fact, definitions, state, assumptions)
}

/// Every allocation a held fold could own, in any case `assumptions` leave
/// open, read at `state`. `None` if there may be others: it can own another
/// resource, or an allocation its arguments do not name. The work is the
/// clauses of its definition, each once.
fn allocations_a_fold_could_own(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<(Pointer, AllocationSize)>> {
    let (name, arguments, instance) = match fact.resource() {
        Resource::Composite { name, arguments } => (name.as_str(), arguments, None),
        Resource::Instance(instance) => (instance.name(), instance.arguments(), Some(instance)),
        _ => return None,
    };
    let definition = composite_definition(definitions, name)?;
    let arms = instance
        .and_then(|instance| matched_fold(instance, definitions, assumptions))
        .map_or_else(
            || {
                let matched = definition.matched.iter();
                matched.flat_map(|matched| &matched.arms).collect()
            },
            |(_, arms)| arms,
        );
    if definition.payloads.is_some()
        || !definition.children.is_empty()
        || arms.iter().any(|arm| !arm.children.is_empty())
    {
        return None;
    }
    let values: Vec<_> = arguments
        .iter()
        .map(|argument| argument.as_program_value().cloned())
        .collect();
    let evaluation = at_arguments(definition, &values, state);
    let mut allocations = Vec::new();
    let in_arms = arms.iter().flat_map(|arm| &arm.contains);
    for clause in definition.contains.iter().chain(in_arms) {
        crate::instrumentation::record_deterministic_work(1);
        match clause.term() {
            ResourceTerm::Memory(_) => {}
            ResourceTerm::Token {
                name, arguments, ..
            } if name == ResourceFact::ALLOCATION_RESOURCE_NAME => {
                let mut budget = ExecutionBudget::beside_live_state();
                // The fold evaluated the clause of the case it is in, so that
                // `n * 8` has its one defined value there.
                let mut in_case = assumptions.clone();
                for argument in arguments {
                    let paths = crate::kernel::spec::evaluate_resource_child_argument_paths(
                        &evaluation,
                        argument,
                        &in_case,
                        &BTreeMap::new(),
                        &BTreeMap::new(),
                        &mut budget,
                    )
                    .ok()?;
                    let mut defined = paths
                        .into_iter()
                        .filter(|path| matches!(path.outcome, ExpressionOutcome::Value(_)));
                    let (Some(path), None) = (defined.next(), defined.next()) else {
                        return None;
                    };
                    in_case =
                        assumptions_with_path_context(&in_case, &path.facts, &path.obligations);
                }
                let token =
                    evaluate_function_resource_spec(&evaluation, clause, &in_case, &mut budget)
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
/// resources to `pending`.
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    certain: bool,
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
    let evaluation = at_arguments(definition, &values, state);
    // A fold whose condition is known to be false owns nothing.
    if definition.condition.as_ref().is_some_and(|condition| {
        let mut budget = ExecutionBudget::beside_live_state();
        evaluate_guarded_contract_condition(condition, &evaluation, assumptions, &mut budget)
            == Some(false)
    }) {
        return;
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
                    blocks.push((pointer.clone(), bytes));
                }
            }
            _ => {}
        }
    }
}

/// Those of `blocks` that nothing in `held` could own. An allocation could own
/// a block it is not proven apart from, unless
/// - it was held `before` too, beside the fold that owned the block,
/// - the facts say that the two are different, as `ensures result != p` does of
///   the block or of one of a call's `arguments` at its address, or
/// - it is one of those in `taken`, which were given up beside that fold.
///
/// A fold with no resource inside it owns only allocations that its cases name.
/// Any other fold not known to own none could own any block, so the folds are
/// asked once for all blocks.
pub(in crate::kernel) fn blocks_left_unowned<'a>(
    blocks: Vec<(Pointer, AllocationSize)>,
    taken: Vec<(Pointer, AllocationSize)>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
    arguments: &[ProgramValue],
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
        let mut decided = std::borrow::Cow::Borrowed(assumptions);
        let could_own = match fact.resource() {
            Resource::Composite { name, .. } => may_own(name),
            Resource::Instance(instance) => {
                may_own(instance.name()) && {
                    // An `ensures` such as `result == 0` may show it empty.
                    let model = instance_arm_model_facts(instance, definitions, state, assumptions);
                    for shown in model {
                        decided =
                            std::borrow::Cow::Owned(decided.into_owned().assume_proposition(shown));
                    }
                    matched_fold(instance, definitions, &decided)
                        .is_none_or(|(_, arms)| arms.iter().any(arm_may_own))
                }
            }
            _ => false,
        };
        if could_own {
            let Some(named) = allocations_a_fold_could_own(fact, definitions, state, &decided)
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
    let named = std::cell::OnceCell::new();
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
                    || allocations_known_apart(
                        &block.0,
                        pointer,
                        named.get_or_init(|| NamedByCall::new(arguments, assumptions)),
                        assumptions,
                    )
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
