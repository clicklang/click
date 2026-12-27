//! The blocks a matched fold can own at its own arguments.
//!
//! A fold whose arm is not known has no definite allocation to free, so a call
//! or loop that gives it up records the block an arm would own as possibly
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

/// The instance `fact` owns.
pub(super) fn owned_instance(fact: &ResourceFact) -> Option<&ResourceInstance> {
    match fact.resource() {
        Resource::Instance(instance) if fact.is_own() => Some(instance),
        _ => None,
    }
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

/// The allocations the arms of the folds in `given_up` own at a parameter of
/// the fold, except at null, read at `state`. A block an arm reaches through
/// memory or a child is not among them. The work is the folds' own clauses.
pub(in crate::kernel) fn blocks_of_given_up_folds<'a>(
    given_up: impl Iterator<Item = &'a ResourceInstance>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, AllocationSize)> {
    let mut blocks = Vec::new();
    for instance in given_up {
        let Some((definition, arms)) = matched_fold(instance, definitions, assumptions) else {
            continue;
        };
        let mut evaluation = ExecutionState::at_state(state);
        for (parameter, argument) in definition
            .parameters
            .iter()
            .zip(instance.arguments().iter())
        {
            if let Some(value) = argument.as_program_value() {
                evaluation.locals.set_typed(
                    parameter.binding_name().clone(),
                    value.clone(),
                    parameter.program_type(),
                );
            }
        }
        for clause in arms.iter().flat_map(|arm| &arm.contains) {
            crate::instrumentation::record_deterministic_work(1);
            let at_parameter = matches!(clause.term(), ResourceTerm::Token { name, arguments, .. }
                if name == ResourceFact::ALLOCATION_RESOURCE_NAME
                    && matches!(arguments.first(), Some(SpecExpression::ProgramExpression(ProgramExpression::Variable(name)))
                        if definition.parameters.iter().any(|parameter| parameter.binding_name() == name)));
            if !at_parameter || clause.access() != ResourceAccessMode::Own {
                continue;
            }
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
    }
    blocks
}

/// Those of `blocks` that nothing in `held` could own. An allocation could own
/// a block it is not proven apart from; a folded resource not known to own
/// none could own any of them, so the folds are asked once for all blocks.
pub(in crate::kernel) fn blocks_left_unowned<'a>(
    mut blocks: Vec<(Address, AllocationSize)>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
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
            allocations.push(allocation);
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
