//! What folded resources state in their bodies.
//!
//! A body fact such as `fact o->p == q` holds while the resource is held, so a
//! reader may use it without the proof unfolding the resource.

use super::*;

/// The facts that the owned resources in `resources` that may own a block, and
/// those their bodies own, state in their bodies, read at `state` as `unfold`
/// would publish them. A body that is matched, has witnesses, or is under a
/// condition not known to hold states nothing. The work is the selected
/// families' members and their bodies.
pub(super) fn facts_stated_by_folds(
    resources: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<Proposition> {
    let may_own_a_block = |name: &str| {
        resource_definition(definitions, name)
            .is_some_and(CompositeResourceDefinition::may_own_allocation)
    };
    let mut facts = Vec::new();
    // Instances state theirs as they are opened, and leave the composites
    // their bodies own.
    let (opened, _) = with_instances_opened(
        resources,
        definitions,
        CompositeResourceDefinition::may_own_allocation,
        || state.clone(),
        assumptions,
        Some(&mut facts),
    );
    let assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads();
    let mut pending = opened
        .owned_folded_of_families(may_own_a_block)
        .map(|fact| (fact.clone(), BTreeSet::new()))
        .collect::<Vec<_>>();
    while let Some((fact, mut inside)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        let Resource::Composite { name, arguments } = fact.resource() else {
            continue;
        };
        let Some(definition) = resource_definition(definitions, name).filter(|definition| {
            definition.matched.is_none()
                && definition.witnesses.is_empty()
                && definition.parameters.len() == arguments.len()
        }) else {
            continue;
        };
        if !inside.insert(definition.name()) {
            continue;
        }
        let mut evaluation = ExecutionState::at_resource_state(state);
        for (parameter, argument) in definition.parameters.iter().zip(arguments.iter()) {
            if let Some(argument) = argument.as_program_value() {
                evaluation = evaluation
                    .with_retained_local(parameter.binding_name().clone(), argument.clone().into());
            }
        }
        let mut budget = ExecutionBudget::beside_live_state();
        if evaluate_composite_resource_body_condition(
            definition,
            &evaluation,
            &assumptions,
            &mut budget,
        ) != Some(true)
        {
            continue;
        }
        facts.extend(lowered_body_facts(
            &evaluation,
            &definition.contains,
            definition.facts.iter().collect(),
            &assumptions,
        ));
        for clause in &definition.contains {
            crate::instrumentation::record_deterministic_work(1);
            if clause.access() == ResourceAccessMode::Own
                && let ResourceTerm::Composite { name, .. } = clause.term()
                && may_own_a_block(name)
                && let Ok(Ok(child)) =
                    evaluate_function_resource_spec(&evaluation, clause, &assumptions, &mut budget)
            {
                pending.push((child, inside.clone()));
            }
        }
    }
    facts
}
