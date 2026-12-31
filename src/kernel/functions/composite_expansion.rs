//! Expanding composite resources into their member facts and instantiating composite and population propositions at a state.

use super::*;
use crate::kernel::ContractEntryRefusal;

/// Whether a composite fact names the base of `pointer` among its pointer
/// arguments by structure: the same pointer, or one that `pointer` is a
/// constant offset from.
pub(super) fn composite_names_pointer_base(composite: &ResourceFact, pointer: &Address) -> bool {
    let Resource::Composite { arguments, .. } = composite.resource() else {
        return false;
    };
    arguments.iter().any(|argument| {
        let crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(argument)) = argument
        else {
            return false;
        };
        argument.address() == pointer
            || pointer
                .shared_element_index_from_base_with_width(argument.address(), 1)
                .is_some()
    })
}

pub(super) fn expand_composite_resource_context(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    at: CompositeRead<'_>,
    assumptions: &PureFactContext,
) -> Result<(ResourceContext, Vec<ResourceFact>), ContractEntryRefusal> {
    expand_composite_resource_context_with_footprints(context, definitions, at, assumptions, None)
}

pub(super) fn expand_composite_resource_context_with_footprints(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    at: CompositeRead<'_>,
    assumptions: &PureFactContext,
    footprints: Option<&CallFootprints<'_>>,
) -> Result<(ResourceContext, Vec<ResourceFact>), ContractEntryRefusal> {
    let mut expanded = context.clone();
    let mut composites = Vec::new();
    let roots = context.composite_facts().cloned().collect::<Vec<_>>();
    for root in roots {
        if let Some(next) = footprints.and_then(|bodies| bodies.open(&expanded, &root)) {
            expanded = next;
            composites.push(root);
            continue;
        }
        expanded = expand_composite_resource_tree(
            &expanded,
            &root,
            definitions,
            at,
            assumptions,
            &[],
            &mut composites,
        )?;
    }
    Ok((expanded, composites))
}

pub(super) fn expand_composite_resource_tree(
    context: &ResourceContext,
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: CompositeRead<'_>,
    assumptions: &PureFactContext,
    ancestors: &[String],
    composites: &mut Vec<ResourceFact>,
) -> Result<ResourceContext, ContractEntryRefusal> {
    if !context.facts().contains(composite) {
        return Ok(context.clone());
    }
    // One fact stands for the instance here, so its body, its relations and
    // its facts name the same pointers.
    let identified = context.identified(composite, None);
    let composite = &identified;
    let Resource::Composite { name, .. } = composite.resource() else {
        return Ok(context.clone());
    };
    let definition = &definitions[definitions
        .binary_search_by(|definition| {
            crate::instrumentation::record_deterministic_work(1);
            definition.name().cmp(name)
        })
        .map_err(|_| {
            ContractEntryRefusal::Internal(format!("missing definition of composite `{name}`"))
        })?];
    if definition.is_recursive() && ancestors.iter().any(|ancestor| ancestor == name) {
        return Ok(context.clone());
    }
    let (mut expanded, children, _) = checked_expand_composite_resource_fact_with_children(
        context,
        composite,
        definitions,
        at,
        assumptions,
    )?;
    // The body stayed closed when this very instance is still held; an equal
    // one beside it says nothing about this one.
    let still_closed = match composite.owned_held_instance() {
        Some(instance) => expanded.holds_instance(instance),
        None => expanded.facts().contains(composite),
    };
    if still_closed {
        return Ok(expanded);
    }
    composites.push(composite.clone());
    let mut child_ancestors = ancestors.to_vec();
    child_ancestors.push(name.clone());
    for (index, mut child) in children.into_iter().enumerate() {
        // A child counted by a term is an instance of its own once the count
        // is known to be one. Every reading of this body names it the same,
        // apart from the children the clauses count by a literal.
        let identity = composite
            .owned_held_instance()
            .filter(|_| {
                matches!(child.resource(), Resource::Composite { .. })
                    && child.owned_quantity() != Some(1)
            })
            .map(|outer| outer.inside(definition.contains().len() + index));
        if let Some((held, unit)) = expanded.with_known_unit(&child, identity, assumptions) {
            (expanded, child) = (held, unit);
        }
        if matches!(child.resource(), Resource::Composite { .. }) {
            expanded = expand_composite_resource_tree(
                &expanded,
                &child,
                definitions,
                at,
                assumptions,
                &child_ancestors,
                composites,
            )?;
        }
    }
    Ok(expanded)
}

pub(in crate::kernel) fn expand_all_composite_resource_facts_and_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<(ResourceContext, Vec<Proposition>)> {
    checked_expand_all_composite_resource_facts_and_propositions_at_state(
        context,
        definitions,
        state,
        assumptions,
    )
    .ok()
}

pub(in crate::kernel) fn checked_expand_all_composite_resource_facts_and_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(ResourceContext, Vec<Proposition>), ContractEntryRefusal> {
    expand_composite_body_propositions_at_state(context, definitions, state, assumptions, None)
}

/// The facts a call can publish from folded resources returned to its caller.
pub(super) fn returned_composite_body_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let mut anonymous_witnesses = Vec::new();
    let (_, propositions) = expand_composite_body_propositions_at_state(
        context,
        definitions,
        state,
        assumptions,
        Some(&mut anonymous_witnesses),
    )
    .ok()?;
    let witnesses = PrivateResourceWitnesses::new(
        anonymous_witnesses,
        context.facts().iter().map(ResourceFact::resource),
    );
    Some(
        propositions
            .into_iter()
            .map(|fact| witnesses.close(fact))
            .collect(),
    )
}

/// A folded resource's witnesses are private unless the resource description
/// already names them among its arguments.
pub(in crate::kernel) struct PrivateResourceWitnesses(Vec<AnonymousResourceWitness>);

impl PrivateResourceWitnesses {
    pub(in crate::kernel) fn new<'a>(
        mut witnesses: Vec<AnonymousResourceWitness>,
        visible_resources: impl IntoIterator<Item = &'a Resource>,
    ) -> Self {
        if !witnesses.is_empty() {
            let mut visible = BTreeSet::new();
            for resource in visible_resources {
                crate::kernel::reasoning::collect_resource_bitvector_variables(
                    resource,
                    &mut visible,
                );
            }
            let mut seen = BTreeSet::new();
            witnesses.retain(|witness| {
                !visible.contains(&witness.variable) && seen.insert(witness.variable)
            });
        }
        Self(witnesses)
    }

    pub(in crate::kernel) fn close(&self, mut fact: Proposition) -> Proposition {
        // Composition backs separation queries for the actual owned cells.
        if self.0.is_empty() || matches!(fact, Proposition::ResourceComposition(_)) {
            return fact;
        }
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::collect_proposition_bitvector_variables(&fact, &mut variables);
        for witness in self.0.iter().rev() {
            if variables.contains(&witness.variable)
                && let Some(closed) = crate::kernel::quantifiers::close_exists(
                    witness.name.clone(),
                    witness.variable,
                    witness.sort.clone(),
                    &fact,
                )
            {
                fact = closed;
            }
        }
        fact
    }
}

fn expand_composite_body_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
    mut anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Result<(ResourceContext, Vec<Proposition>), ContractEntryRefusal> {
    let at = state.program_point();
    let (prepared, mut controls) =
        expand_checked_authority_controls(context, definitions, state, assumptions)?;
    let (expanded, composites) = expand_composite_resource_context(
        &prepared,
        definitions,
        CompositeRead::State(state),
        assumptions,
    )?;
    controls.extend(composites);
    let mut propositions = Vec::new();
    // `assumptions` extended by `propositions[..extended]`: each composite's
    // facts are evaluated under every proposition before them, and the
    // context grows by the new ones instead of being rebuilt per composite.
    let mut fact_assumptions = assumptions.clone();
    let mut extended = 0;
    for composite in controls {
        let name = match composite.resource() {
            Resource::Composite { name, .. } => name,
            _ => {
                return Err(ContractEntryRefusal::Internal(
                    "expected an opened composite".into(),
                ));
            }
        };
        let internal =
            |detail| ContractEntryRefusal::Internal(format!("composite `{name}`: {detail}"));
        // Preserve the bounds of each declared leaf before adjacent resources
        // normalize into a larger range. The proof can cite either slice.
        let loadable = evaluate_composite_resource_loadable_propositions(
            &composite,
            definitions,
            &at,
            assumptions,
        )
        .ok_or_else(|| internal("could not establish the loadability of its declared members"))?;
        propositions.extend(loadable);
        let relations = if let Resource::Composite { name, .. } = composite.resource()
            && let Some(definition) = definitions
                .iter()
                .find(|definition| definition.name() == name)
            && definition.contains_direct_authority()
        {
            let children = state
                .checked_authority_wrapper_body(&composite, definition, assumptions)
                .map_err(|reason| {
                    ContractEntryRefusal::Internal(format!(
                        "could not read the authority carried by composite `{name}`: {reason}",
                    ))
                })?;
            let child_context = ResourceContext::new_with_equalities(assumptions)
                .install_established_partition(
                    coalesce_written_resource_descriptions(children.clone(), assumptions),
                    assumptions,
                )
                .map_err(|_| internal("could not compose the checked authority members"))?
                .0;
            let mut relations = vec![Proposition::ResourceComposition(child_context)];
            let described = state.description();
            for child in children {
                if let Some(owned) = child.owned_resource()
                    && containment_can_be_stated(composite.resource(), owned, definitions)
                {
                    relations.push(Proposition::ResourceContains {
                        parent: Box::new(
                            composite.resource().described_in(definitions, &described),
                        ),
                        child: Box::new(owned.described_in(definitions, &described)),
                    });
                }
            }
            relations
        } else {
            composite_resource_relation_propositions(
                &composite,
                definitions,
                CompositeRead::State(state),
                &state.description(),
                assumptions,
                anonymous_witnesses.as_deref_mut(),
            )
            .ok_or_else(|| internal("could not establish its declared member relationships"))?
        };
        propositions.extend(relations);
        fact_assumptions =
            assumptions_with_propositions(&fact_assumptions, &propositions[extended..]);
        extended = propositions.len();
        // Evaluate declared facts at the same point as the expanded body.
        let instantiated = instantiate_composite_resource_facts_in_state(
            &composite,
            definitions,
            state.clone(),
            &expanded,
            &fact_assumptions,
            anonymous_witnesses.as_deref_mut(),
        )
        .ok_or_else(|| internal("could not evaluate a declared fact over its checked body"))?;
        propositions.extend(instantiated.propositions);
    }
    Ok((expanded, propositions))
}

pub(in crate::kernel) fn evaluate_resource_population_fact_propositions(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    checked_evaluate_resource_population_fact_propositions(context, definitions, state, assumptions)
        .ok()
}

pub(in crate::kernel) fn checked_evaluate_resource_population_fact_propositions(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<Proposition>, ContractEntryRefusal> {
    let mut populations = BTreeSet::<(String, ResourceArguments)>::new();
    for fact in context.facts() {
        let (name, arguments) = match fact.resource() {
            Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_) => {
                continue;
            }
            Resource::Composite { name, arguments } | Resource::Token { name, arguments } => {
                (name, arguments)
            }
            Resource::Memory(_)
            | Resource::PopulationAuthority(_)
            | Resource::Instance(_)
            | Resource::ConditionalMutexGuard(_)
            | Resource::Completion(_)
            | Resource::MutexGuard(_)
            | Resource::MutexLive(_)
            | Resource::MutexUse(_)
            | Resource::Publication(_)
            | Resource::Iterated(_) => continue,
        };
        // Definition facts describe a unit. A possibly empty population has
        // no body to project, even if its descriptor names one.
        if fact.has_proven_positive_quantity(assumptions) {
            populations.insert((name.clone(), arguments.clone()));
        }
    }
    let mut propositions = Vec::<Proposition>::new();
    for (name, arguments) in populations {
        let Some(definition) = resource_definition(definitions, &name) else {
            continue;
        };
        let internal =
            |detail| ContractEntryRefusal::Internal(format!("population of `{name}`: {detail}"));
        if definition.parameters().len() != arguments.len() {
            return Err(internal(
                "the number of arguments differs from the definition",
            ));
        }
        // Resource expansion checks ownership relations, but a composite's
        // declared pure facts must also be checked from the kernel-side body
        // state. A body with no facts has no additional proposition to
        // validate here.
        if definition.facts().is_empty() {
            continue;
        }
        let mut population_state = state.clone();
        population_state
            .locals
            .bind_resource_parameters(definition.parameters(), &arguments)
            .map_err(|refusal| match refusal {
                ResourceParameterRefusal::NotProgramValue => {
                    internal("an argument is not a program value")
                }
                ResourceParameterRefusal::WrongType(_) => {
                    internal("an argument has the wrong type")
                }
            })?;
        bind_composite_witnesses(
            definition,
            &arguments,
            &mut population_state,
            WitnessedBody::Held,
            assumptions,
        )
        .ok_or_else(|| internal("could not bind the resource witnesses"))?;
        let evaluation_assumptions = assumptions
            .clone()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads()
            // A count can read through the witness just bound above. Its
            // well-formedness belongs to this opening, not the outer entry.
            .project_held_resource_body();
        if evaluate_composite_resource_body_condition(
            definition,
            &population_state,
            &evaluation_assumptions,
            &mut ExecutionBudget::beside_live_state(),
        ) != Some(true)
        {
            continue;
        }
        let mut budget = ExecutionBudget::beside_live_state();
        // Definition facts are justified by the population body, even while
        // that body is opaque in the surface proof context. Expose the body
        // only in this kernel-local state so heap-dependent invariants can
        // discharge their own loadability obligations.
        let Some((_, members)) =
            definition.selected_members(&population_state, &evaluation_assumptions)
        else {
            continue;
        };
        if members
            .iter()
            .any(|child| matches!(child.term(), ResourceTerm::PopulationAuthority { .. }))
        {
            let head = ResourceFact::own(Resource::Composite {
                name: name.clone(),
                arguments: arguments.clone(),
            });
            let projected = population_state
                .checked_authority_wrapper_projection(&head, definition, &evaluation_assumptions)
                .map_err(|reason| {
                    ContractEntryRefusal::Internal(format!(
                        "could not project the population of `{name}`: {reason}",
                    ))
                })?;
            population_state.resources = projected;
        } else {
            for (index, contained) in members.iter().enumerate() {
                let body_resource = evaluate_function_resource_spec(
                    &population_state,
                    contained,
                    &evaluation_assumptions,
                    &mut budget,
                )
                .map_err(|limit| {
                    ContractEntryRefusal::from_limit(
                        &format!(
                            "could not lower member {} of population `{name}`",
                            index + 1
                        ),
                        limit,
                    )
                })?
                .map_err(|error| {
                    ContractEntryRefusal::from_resource_error(
                        &format!(
                            "could not evaluate member {} of population `{name}`",
                            index + 1
                        ),
                        &error,
                    )
                })?;
                if !population_state
                    .resources
                    .satisfies_fact(&body_resource, &evaluation_assumptions)
                {
                    population_state.resources = population_state
                        .resources
                        .install_established_partition(
                            [body_resource.clone()],
                            &evaluation_assumptions,
                        )
                        .map_err(|_| internal("could not compose a checked population member"))?
                        .0;
                }
                population_state = call_initialization::with_evaluated_body_clause(
                    population_state,
                    contained,
                    &body_resource,
                    &evaluation_assumptions,
                );
            }
        }
        let mut fact_assumptions = assumptions.clone();
        let mut pending = definition.facts().iter().enumerate().collect::<Vec<_>>();
        while !pending.is_empty() {
            let mut next_pending = Vec::new();
            let mut made_progress = false;
            for (fact_index, population_fact) in pending {
                let evaluation_assumptions = fact_assumptions
                    .clone()
                    .allow_symbolic_contract_loads()
                    .prefer_symbolic_external_loads()
                    // Opening a held composite assumes the body its fold established.
                    .assume_entry_clause_spans()
                    .assume_held_resource_domains();
                // Resource-definition loadability facts are symbolic summaries;
                // their owning range supplies the concrete validity check when
                // the resource is used. Do not turn an unconstrained summary
                // endpoint into a failed definition during population setup.
                let paths = lower_spec_proposition_at_state_without_range_guards(
                    &population_state,
                    population_fact,
                    None,
                    &evaluation_assumptions,
                    &mut budget,
                )
                .map_err(|limit| {
                    ContractEntryRefusal::from_limit(
                        &format!(
                            "could not lower fact {} of population `{name}`",
                            fact_index + 1
                        ),
                        limit,
                    )
                })?;
                let [path] = paths.as_slice() else {
                    next_pending.push((fact_index, population_fact));
                    continue;
                };
                if !path.obligations.iter().all(|obligation| {
                    if required_obligation_is_exactly_discharged(
                        &fact_assumptions,
                        obligation.proposition(),
                    ) {
                        return true;
                    }
                    let Proposition::MemoryLoadable {
                        memory: obligation_memory,
                        base,
                        bytes,
                        wide: false,
                        ..
                    } = obligation.proposition()
                    else {
                        return false;
                    };
                    memory_states_proven_equal_at_pointer(
                        obligation_memory,
                        population_state.memory(),
                        base,
                        &fact_assumptions,
                    ) && bytes.as_const().is_some_and(|bytes| {
                        resource_context_has_read(
                            population_state.resources(),
                            base,
                            bytes,
                            &fact_assumptions,
                        )
                    })
                }) {
                    next_pending.push((fact_index, population_fact));
                    continue;
                }
                for obligation in &path.obligations {
                    fact_assumptions =
                        fact_assumptions.assume_proposition(obligation.proposition().clone());
                }
                for path_fact in &path.facts {
                    let proposition = path_fact.proposition().clone();
                    if !propositions.contains(&proposition) {
                        propositions.push(proposition.clone());
                    }
                    fact_assumptions = fact_assumptions.assume_proposition(proposition);
                }
                if !propositions.contains(&path.proposition) {
                    propositions.push(path.proposition.clone());
                }
                fact_assumptions = fact_assumptions.assume_proposition(path.proposition.clone());
                made_progress = true;
            }
            if !made_progress {
                return Err(internal(
                    "could not evaluate its declared facts over the checked body",
                ));
            }
            pending = next_pending;
        }
    }
    Ok(propositions)
}

pub(in crate::kernel) fn evaluate_composite_resource_relation_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: CompositeRead<'_>,
    described: &StateDescription,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    composite_resource_relation_propositions(
        composite,
        definitions,
        at,
        described,
        assumptions,
        None,
    )
}

fn composite_resource_relation_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: CompositeRead<'_>,
    described: &StateDescription,
    assumptions: &PureFactContext,
    anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Option<Vec<Proposition>> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = at.evaluation();
    state
        .locals
        .bind_resource_parameters(definition.parameters(), arguments)
        .ok()?;
    bind_composite_witness_values(
        definition,
        arguments,
        &mut state,
        WitnessedBody::Held,
        None,
        assumptions,
        None,
        anonymous_witnesses,
        None,
    )?;
    let mut budget = ExecutionBudget::beside_live_state();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .project_held_resource_body();
    let mut child_facts = Vec::new();
    let mut children = Vec::new();
    let body_active = evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )?;
    for contained in if body_active {
        definition
            .selected_members(&state, &evaluation_assumptions)?
            .1
    } else {
        &[]
    } {
        let child_result = evaluate_function_resource_spec(
            &state,
            contained,
            &evaluation_assumptions,
            &mut budget,
        );
        let Ok(Ok(child)) = child_result else {
            return None;
        };
        state.resources = state.resources.clone().unchecked_with_fact(child.clone());
        state = call_initialization::with_evaluated_body_clause(
            state,
            contained,
            &child,
            &evaluation_assumptions,
        );
        if composite.is_own()
            && let Some(owned_child) = child.owned_resource()
        {
            children.push(owned_child.clone());
        }
        child_facts.push(child);
    }
    let mut propositions = Vec::new();
    if composite.is_own() {
        // The child context is the compact authority for ownership-derived
        // separation. Publishing one carrier lets certification answer
        // member-pair queries on demand instead of materializing O(N^2)
        // `ResourceSeparate` propositions.
        let child_context = ResourceContext::new_with_equalities(assumptions)
            .install_established_partition(
                coalesce_written_resource_descriptions(child_facts, assumptions),
                assumptions,
            )
            .ok()?
            .0;
        propositions.push(Proposition::ResourceComposition(child_context));
    }
    for child in &children {
        if !containment_can_be_stated(composite.resource(), child, definitions) {
            continue;
        }
        propositions.push(Proposition::ResourceContains {
            parent: Box::new(composite.resource().described_in(definitions, described)),
            child: Box::new(child.described_in(definitions, described)),
        });
    }
    Some(propositions)
}

/// The held body's exact ranges, including their pointer provenances and
/// selected bounds. Later clauses may read the cells declared before them
/// in a scratch view context; the caller's composite remains folded.
pub(in crate::kernel) fn evaluate_composite_resource_memory_ranges(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Vec<MemoryRange>> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = ExecutionState::at_point(at);
    state
        .locals
        .bind_resource_parameters(definition.parameters(), arguments)
        .ok()?;
    bind_composite_witnesses(
        definition,
        arguments,
        &mut state,
        WitnessedBody::Held,
        assumptions,
    )?;
    let mut budget = ExecutionBudget::beside_live_state();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .project_held_resource_body();
    if !evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )? {
        return Some(Vec::new());
    }

    let mut ranges = Vec::new();
    let (_, members) = definition.selected_members(&state, &evaluation_assumptions)?;
    let mut clauses = members
        .iter()
        .filter(|resource| resource.memory_segment().is_some())
        .peekable();
    while let Some(resource) = clauses.next() {
        let outcome =
            evaluate_function_resource_spec(&state, resource, &evaluation_assumptions, &mut budget);
        let evaluated = match outcome.ok()? {
            Ok(resource) => resource,
            Err(_) => return None,
        };
        let range = evaluated.memory_range()?;
        ranges.push(range.clone());
        // Later body cells may be addressed through this one. The held
        // composite already supplies its declared cell; expose only a view
        // in this scratch evaluation, leaving the actual head folded.
        if clauses.peek().is_some() {
            state.resources = state
                .resources
                .clone()
                .unchecked_with_fact(ResourceFact::view_memory(range.clone()));
            state = call_initialization::with_evaluated_body_clause(
                state,
                resource,
                &evaluated,
                &evaluation_assumptions,
            );
        }
    }
    Some(ranges)
}

pub(in crate::kernel) fn evaluate_composite_resource_loadable_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let ranges =
        evaluate_composite_resource_memory_ranges(composite, definitions, at, assumptions)?;
    let mut propositions = Vec::new();
    for range in ranges {
        propositions.extend(crate::kernel::admitted_memory_range_span_facts(&range));
        propositions.push(range.loadable_fact(at.seen_memory().memory(), at.path_link().clone()));
    }
    Some(propositions)
}

/// What `composite`'s body states about its arguments alone, instantiated at
/// no state. A body that reads state, through its condition, a witness or a
/// fact, cannot be instantiated without one.
pub(in crate::kernel) fn evaluate_composite_resource_fact_propositions_at_no_state(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let Resource::Composite { name, .. } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    let reads_no_state = definition.witnesses().is_empty()
        && definition
            .condition()
            .is_none_or(spec_proposition_is_state_independent)
        && definition
            .facts()
            .iter()
            .all(spec_proposition_is_state_independent);
    if !reads_no_state {
        return None;
    }
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        ExecutionState::stateless(),
        resources,
        assumptions,
        None,
    )
    .map(|instantiated| instantiated.propositions)
}

/// One state-specific instantiation of the resource's already-lowered
/// definition. The indexed declared facts retain source correspondence for
/// presentation, without lowering the Click source a second time.
#[derive(Default)]
pub struct InstantiatedCompositeResourceFacts {
    pub propositions: Vec<Proposition>,
    pub declared: Vec<(usize, Proposition)>,
}

#[cfg(test)]
pub(crate) fn instantiate_composite_resource_facts(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    memory: &SymbolicMemory,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_at(
        composite,
        definitions,
        &ProgramPoint::starting_at(memory),
        resources,
        assumptions,
    )
}

/// Instantiate the definition in a frame at the selected observation point.
pub fn instantiate_composite_resource_facts_at(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        ExecutionState::at_point(at),
        resources,
        assumptions,
        None,
    )
}

/// Instantiate the definition in `state`, which keeps its populations: a
/// fact that counts members reads them there.
pub fn instantiate_composite_resource_facts_in(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        state.clone(),
        resources,
        assumptions,
        None,
    )
}

/// The compiled definition of `composite` and `state` with the definition's
/// parameters bound to the instance's arguments.
fn bind_composite_resource_parameters<'d>(
    composite: &Resource,
    definitions: &'d [CompositeResourceDefinition],
    state: &ExecutionState,
) -> Result<(&'d CompositeResourceDefinition, ExecutionState), String> {
    let Resource::Composite { name, arguments } = composite else {
        return Err("expected a composite resource".to_owned());
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)
        .ok_or_else(|| format!("resource `{name}` has no compiled definition"))?;
    if definition.parameters().len() != arguments.len() {
        return Err(format!(
            "resource `{name}` expects {} argument(s), got {}",
            definition.parameters().len(),
            arguments.len()
        ));
    }
    let mut state = state.clone();
    state
        .locals
        .bind_resource_parameters(definition.parameters(), arguments)
        .map_err(|refusal| match refusal {
            ResourceParameterRefusal::NotProgramValue => {
                format!("resource `{name}` argument is not a program value")
            }
            ResourceParameterRefusal::WrongType(index) => format!(
                "resource `{name}` argument for `{}` has the wrong type",
                definition.parameters()[index].name()
            ),
        })?;
    Ok((definition, state))
}

/// A guarded composite's body condition, lowered at `state` from the
/// compiled definition at the instance's arguments; `None` for an
/// unguarded body. The condition reads only the definition's parameters.
pub fn lower_composite_resource_condition(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Option<Proposition>, String> {
    let (definition, state) = bind_composite_resource_parameters(composite, definitions, state)?;
    let Some(condition) = definition.condition() else {
        return Ok(None);
    };
    crate::kernel::program_lower_spec_proposition_with_checked_obligations(
        &state,
        condition,
        Some(&state),
        assumptions,
        assumptions,
    )
    .map(|(proposition, ..)| Some(proposition))
    .map_err(|refusal| refusal.message)
}

/// The body facts a `fold` of `composite` must establish, lowered at `state`
/// from the compiled definition. Keep each source index, introduction chain
/// and evaluation obligation with the proposition they came from. The
/// facts are requirements: they are not assumed, and a fact whose lowering
/// is refused names the refusal. A source fact that names a predicate
/// compiles to the named fact followed by its unfolded definition; the
/// named fact is the requirement, and the definition follows from it.
pub fn lower_composite_resource_required_facts(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<ResourceBodyClauseRecord>, String> {
    let (definition, mut state) =
        bind_composite_resource_parameters(composite.resource(), definitions, state)?;
    let (name, arguments) = match composite.resource() {
        Resource::Composite { name, arguments } => (name, arguments),
        _ => unreachable!("the parameters were bound for a composite"),
    };
    bind_composite_witness_values(
        definition,
        arguments,
        &mut state,
        WitnessedBody::Described,
        None,
        assumptions,
        None,
        None,
        None,
    )
    .ok_or_else(|| format!("could not bind resource `{name}` witnesses"))?;
    let mut previous_source = None;
    definition
        .facts()
        .iter()
        .enumerate()
        .filter_map(|(index, fact)| {
            let source = definition.fact_source_index(index);
            let companion = source.is_some() && source == previous_source;
            previous_source = source;
            (!companion).then_some((index, source, fact))
        })
        .map(|(index, source, fact)| {
            let source =
                source.ok_or_else(|| format!("resource `{name}` fact {index} has no source"))?;
            let (proposition, _, evaluation, introductions) =
                crate::kernel::program_lower_spec_proposition_with_checked_obligations(
                    &state,
                    fact,
                    Some(&state),
                    assumptions,
                    assumptions,
                )
                .map_err(|refusal| refusal.message)?;
            Ok(ResourceBodyClauseRecord {
                arm: None,
                ordinal: source,
                proposition,
                introductions,
                evaluation,
            })
        })
        .collect()
}

/// The children an `unfold` of `composite` exposes, evaluated at `state` from
/// the compiled definition, one per `contains` clause and in its order. Each
/// child's read supply joins the frame before the next is evaluated, so a
/// later clause may address through a cell an earlier one exposed, as the
/// kernel's own expansion does. A guarded body's caller has already selected
/// it; the condition is not evaluated here.
pub fn lower_composite_resource_contained(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<ResourceFact>, String> {
    let (definition, mut state) =
        bind_composite_resource_body(composite, definitions, state, assumptions)?;
    let Resource::Composite { name, .. } = composite else {
        unreachable!("the parameters were bound for a composite");
    };
    // The kernel's own expansion evaluates a body under the same reading.
    let assumptions = &assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        .read_body_cells_from_storage();
    let mut budget = ExecutionBudget::beside_live_state();
    let (_, members) = definition
        .selected_members(&state, assumptions)
        .ok_or_else(|| {
            format!("match `{name}` on its enum constructor before opening its payload")
        })?;
    let mut children = Vec::with_capacity(members.len());
    for (index, contained) in members.iter().enumerate() {
        // A contained authority is custody, not a footprint: it is named from
        // its declared type, as an instance body names it, and is not
        // required to be held already.
        let child = if matches!(contained.term(), ResourceTerm::PopulationAuthority { .. }) {
            evaluate_population_authority_candidate(
                &state,
                &state,
                contained,
                assumptions,
                &mut budget,
            )
        } else {
            evaluate_function_resource_spec(&state, contained, assumptions, &mut budget)
        }
        .map_err(|limit| {
            format!(
                "could not evaluate member {} of composite `{name}`: {limit:?}",
                index + 1
            )
        })?
        .map_err(|error| {
            format!(
                "could not evaluate member {} of composite `{name}`: {error}",
                index + 1
            )
        })?;
        let child = identify_nested_instance(composite.instance_mark(), index, child, &state);
        state.resources = state
            .resources
            .clone()
            .unchecked_with_fact(resource_clause_read_supply(&child, assumptions));
        state =
            call_initialization::with_evaluated_body_clause(state, contained, &child, assumptions);
        children.push(child);
    }
    Ok(children)
}

fn memory_children(
    children: &[ResourceFact],
) -> impl Iterator<Item = (usize, &MemoryRange)> + Clone {
    children
        .iter()
        .enumerate()
        .filter_map(|(index, child)| Some((index, child.memory_range()?)))
}

/// The clauses [`lower_composite_resource_contained`] paired its children with:
/// those of the enum constructor `names` binds, or the whole body.
fn selected_body_clauses<'a>(
    definition: &'a CompositeResourceDefinition,
    names: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<&'a [ResourceSpec], String> {
    definition
        .selected_members(names, assumptions)
        .map(|(_, clauses)| clauses)
        .ok_or_else(|| {
            format!(
                "match `{}` on its enum constructor before opening its payload",
                definition.name()
            )
        })
}

/// The first of `children`, as [`lower_composite_resource_contained`] returned
/// them, whose clause claims initialized bytes that `state` has not written.
pub fn composite_body_unwritten_range<'a>(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    children: &'a [ResourceFact],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Option<&'a MemoryRange>, String> {
    let (definition, names) =
        bind_composite_resource_body(composite, definitions, state, assumptions)?;
    Ok(call_initialization::unwritten_body_range(
        state,
        &names,
        selected_body_clauses(definition, &names, assumptions)?,
        definitions,
        memory_children(children),
        assumptions,
    ))
}

/// Whether the body of `composite` claims initialized bytes that `state` has
/// not written.
pub(in crate::kernel) fn composite_claims_unwritten_bytes(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<bool, String> {
    let children = lower_composite_resource_contained(composite, definitions, state, assumptions)?;
    composite_body_unwritten_range(composite, definitions, &children, state, assumptions)
        .map(|range| range.is_some())
}

/// The state after opening a held `composite` into `children`, with the
/// initialization its body claims, and what each folded child claims.
pub fn open_composite_body_initialization(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    children: &[ResourceFact],
    state: ExecutionState,
    assumptions: &PureFactContext,
) -> Result<ExecutionState, String> {
    let state =
        open_composite_memory_initialization(composite, definitions, children, state, assumptions)?;
    Ok(call_initialization::with_folded_body_initialization(
        state,
        children.iter(),
        definitions,
        assumptions,
    ))
}

/// [`open_composite_body_initialization`] for the body's own memory clauses.
pub(super) fn open_composite_memory_initialization(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    children: &[ResourceFact],
    state: ExecutionState,
    assumptions: &PureFactContext,
) -> Result<ExecutionState, String> {
    let (definition, names) =
        bind_composite_resource_body(composite, definitions, &state, assumptions)?;
    let clauses = selected_body_clauses(definition, &names, assumptions)?;
    Ok(call_initialization::open_body_initialization(
        state,
        call_initialization::child_segments(clauses, memory_children(children)),
        definition.beside_unwritten,
        assumptions,
    ))
}

/// Adds to `padding` the padded objects the body of the folded `resource`
/// names. The resources a composite nests are read through it, so their bodies
/// count too; `open` holds the definitions being visited, and none is visited
/// inside itself, since the tail of a recursive one is read only once it is
/// unfolded. The clauses of a guarded body count whatever its guard says: that
/// can only forget padding.
pub(super) fn folded_body_padding(
    resource: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
    open: &mut Vec<usize>,
    padding: &mut Vec<(Address, Option<u32>, ObjectPadding)>,
) {
    let name = match resource {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return,
    };
    let Ok(index) = definitions.binary_search_by(|definition| definition.name().cmp(name)) else {
        return;
    };
    crate::instrumentation::record_deterministic_work(1);
    if !definitions[index].may_leave_padding() || open.contains(&index) {
        return;
    }
    let mut add = |segment: &MemorySegment, range: &MemoryRange| {
        if let Some(objects) = segment.padding() {
            padding.extend(call_initialization::opened_padding(
                range,
                objects,
                assumptions,
            ));
        }
    };
    if let Resource::Instance(instance) = resource {
        let children = instance_body_memory_children(instance, definitions, state, assumptions);
        for (segment, range) in instance_child_segments(&definitions[index], &children) {
            add(segment, range);
        }
        return;
    }
    let Ok((definition, names)) =
        bind_composite_resource_body(resource, definitions, state, assumptions)
    else {
        return;
    };
    let Ok(clauses) = selected_body_clauses(definition, &names, assumptions) else {
        return;
    };
    let Ok(children) =
        lower_composite_resource_contained(resource, definitions, state, assumptions)
    else {
        return;
    };
    for (segment, range) in call_initialization::child_segments(clauses, memory_children(&children))
    {
        add(segment, range);
    }
    open.push(index);
    for child in children.iter().filter(|child| child.is_own()) {
        folded_body_padding(
            child.resource(),
            definitions,
            state,
            assumptions,
            open,
            padding,
        );
    }
    open.pop();
}

/// [`open_composite_body_initialization`] for the children
/// [`instance_body_memory_children`] returned.
pub fn open_instance_body_initialization(
    instance: &ResourceInstance,
    definitions: &[CompositeResourceDefinition],
    children: &[(Option<String>, usize, ResourceFact)],
    state: ExecutionState,
    assumptions: &PureFactContext,
) -> ExecutionState {
    let Ok(index) =
        definitions.binary_search_by(|definition| definition.name().cmp(instance.name()))
    else {
        return state;
    };
    let definition = &definitions[index];
    call_initialization::open_body_initialization(
        state,
        instance_child_segments(definition, children),
        definition.beside_unwritten,
        assumptions,
    )
}

/// The clause and range of each of `children`, as
/// [`instance_body_memory_children`] returned them.
fn instance_child_segments<'a>(
    definition: &'a CompositeResourceDefinition,
    children: &'a [(Option<String>, usize, ResourceFact)],
) -> impl Iterator<Item = (&'a MemorySegment, &'a MemoryRange)> {
    children.iter().filter_map(|(variant, index, child)| {
        let clauses = match (variant, &definition.matched) {
            (Some(variant), Some(body)) => {
                &body
                    .arms
                    .iter()
                    .find(|arm| arm.variant == *variant)?
                    .contains
            }
            _ => &definition.contains,
        };
        Some((
            clauses.get(*index)?.term().memory_segment()?,
            child.memory_range()?,
        ))
    })
}

/// What opening `composite` exposes, or folding it packs, at `state`, where
/// the bytes it covers are read from memory, no witness or match chooses its
/// body, and its guard is decided. A false guard leaves an empty body. A
/// member of an authorized family publishes only its own checked facts and
/// gives none.
fn composite_extent(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<ResourceFact>> {
    let ResourceFact::Own(composite @ Resource::Composite { name, .. }, _) = composite else {
        return None;
    };
    let index = definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .ok()?;
    let definition = &definitions[index];
    if !definition.footprint_reads_memory
        || definition.is_authorized()
        || definition.matched.is_some()
        || !definition.witnesses.is_empty()
        || !definition.children.is_empty()
    {
        return None;
    }
    let (_, bound) = bind_composite_resource_parameters(composite, definitions, state).ok()?;
    let mut budget = ExecutionBudget::beside_live_state();
    if !evaluate_composite_resource_body_condition(definition, &bound, assumptions, &mut budget)? {
        return Some(Vec::new());
    }
    lower_composite_resource_contained(composite, definitions, state, assumptions).ok()
}

/// Remember in `after`, which is `before` with `composite` open, what the
/// opening exposed.
pub fn remember_opened_composite(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    before: &ExecutionState,
    after: &mut ExecutionState,
    assumptions: &PureFactContext,
) {
    if let Some(body) = composite_extent(composite, definitions, after, assumptions) {
        after.remember_opened_extent(before, composite.resource(), &body, definitions);
    }
}

/// What folding `composite` from the body `before` holds says of the bytes it
/// covered when it was last opened.
pub fn composite_extents_kept_since_opened(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    before: &ExecutionState,
    after: &mut ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<Proposition> {
    composite_extent(composite, definitions, before, assumptions).map_or_else(Vec::new, |body| {
        after.extents_kept_since_opened(
            before,
            composite.resource(),
            &body,
            definitions,
            assumptions,
        )
    })
}

/// The memory children of a held instance's body that its premises decide,
/// each with the arm variant and the index of the clause that produced it.
///
/// This is the decision [`instance_arm_read_authority`] makes, returning the
/// evaluated children themselves so a caller can name their cells. A selected
/// arm binds its C-typed constructor payloads when the premises know the
/// constructor, so a clause over a payload pointer names its cells. Several
/// possible arms give what every one of them owns, evaluated without
/// payloads: a clause a possible arm cannot evaluate owns nothing for this
/// purpose. An unconditional, unmatched, witness-free body gives its own
/// memory clauses. Anything else gives nothing.
///
/// Cost is one evaluation of the selected arm's memory clauses, or of each
/// possible arm's, with their earlier children as read supply.
pub fn instance_body_memory_children(
    instance: &ResourceInstance,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Option<String>, usize, ResourceFact)> {
    let Ok(index) =
        definitions.binary_search_by(|definition| definition.name().cmp(instance.name()))
    else {
        return Vec::new();
    };
    let definition = &definitions[index];
    if definition.has_conditional_body() || !definition.witnesses.is_empty() {
        return Vec::new();
    }
    let Ok(evaluation) = instance_body_evaluation(state, instance, definition) else {
        return Vec::new();
    };
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // These are the established clauses of the held instance.
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    let Some(body) = definition.matched.as_ref() else {
        if definition.contains.is_empty() {
            return Vec::new();
        }
        return evaluate_memory_children(evaluation, &definition.contains, &evaluation_assumptions)
            .filter(|children| children.iter().all(Option::is_some))
            .map(|children| {
                children
                    .into_iter()
                    .flatten()
                    .map(|(index, fact)| (None, index, fact))
                    .collect()
            })
            .unwrap_or_default();
    };
    let Some(crate::kernel::ResourceFieldValue::Algebraic(model)) =
        instance.fields().get(body.field_index)
    else {
        return Vec::new();
    };
    match decide_resource_model_arm(model, assumptions) {
        ResourceModelArmDecision::Selected(selection) => {
            let Some(arm) = body
                .arms
                .iter()
                .find(|arm| arm.variant == selection.variant())
            else {
                return Vec::new();
            };
            let mut evaluation = evaluation;
            if let ResourceModelArmSelection::Constructor(constructor) = &selection
                && let AlgebraicTermNode::Constructor { fields, .. } = &constructor.node
            {
                for ((name, binding_type), value) in
                    arm.bindings.iter().zip(&arm.binding_types).zip(fields)
                {
                    if let (
                        AlgebraicValueType::Program(_) | AlgebraicValueType::ObjectPointer(_, _),
                        AlgebraicValue::Program(value),
                    ) = (binding_type, value)
                    {
                        evaluation.locals.set_typed(
                            name.clone(),
                            value.clone(),
                            value.program_type(),
                        );
                    }
                }
            }
            evaluate_memory_children(evaluation, &arm.contains, &evaluation_assumptions)
                .filter(|children| children.iter().all(Option::is_some))
                .map(|children| {
                    children
                        .into_iter()
                        .flatten()
                        .map(|(index, fact)| (Some(arm.variant.clone()), index, fact))
                        .collect()
                })
                .unwrap_or_default()
        }
        ResourceModelArmDecision::Possible(variants) => {
            let mut arms = Vec::with_capacity(variants.len());
            for variant in &variants {
                let Some(arm) = body.arms.iter().find(|arm| &arm.variant == variant) else {
                    return Vec::new();
                };
                let Some(children) = evaluate_memory_children(
                    evaluation.clone(),
                    &arm.contains,
                    &evaluation_assumptions,
                ) else {
                    return Vec::new();
                };
                arms.push((arm, children.into_iter().flatten().collect::<Vec<_>>()));
            }
            let Some(((first, children), rest)) = arms.split_first() else {
                return Vec::new();
            };
            // Order follows the first arm's clauses, as the read authority's.
            children
                .iter()
                .filter(|(_, fact)| {
                    // Equal ranges may still differ in whether they claim
                    // written bytes.
                    rest.iter().all(|(_, other)| {
                        other.iter().any(|(_, candidate)| {
                            candidate == fact
                                && promises_no_value(candidate) == promises_no_value(fact)
                        })
                    })
                })
                .map(|(index, fact)| (Some(first.variant.clone()), *index, fact.clone()))
                .collect()
        }
        ResourceModelArmDecision::Open => Vec::new(),
    }
}

pub(super) fn promises_no_value(fact: &ResourceFact) -> bool {
    fact.memory_range()
        .is_some_and(|range| range.promises_no_value)
}

/// Each own or view memory clause of `contains` evaluated at `evaluation`, in
/// clause order, with the clause's index; `None` for a memory clause that
/// does not evaluate there. Earlier children are read supply for later ones.
/// `None` overall only when the evaluation budget is exhausted.
fn evaluate_memory_children(
    mut evaluation: ExecutionState,
    contains: &[ResourceSpec],
    assumptions: &PureFactContext,
) -> Option<Vec<Option<(usize, ResourceFact)>>> {
    let mut budget = ExecutionBudget::beside_live_state();
    let mut children = Vec::new();
    for (index, spec) in contains.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if !matches!(spec.term(), ResourceTerm::Memory(_)) {
            continue;
        }
        let Ok(child) =
            evaluate_function_resource_spec(&evaluation, spec, assumptions, &mut budget)
        else {
            return None;
        };
        let Ok(child) = child else {
            children.push(None);
            continue;
        };
        evaluation.resources = evaluation
            .resources
            .clone()
            .unchecked_with_fact(resource_clause_read_supply(&child, assumptions));
        evaluation =
            call_initialization::with_evaluated_body_clause(evaluation, spec, &child, assumptions);
        children.push(Some((index, child)));
    }
    Some(children)
}

/// `state` with the bytes of a held body's plain memory clauses recorded as
/// written, which its fold checked. `None` only when the evaluation budget is
/// exhausted. Costs nothing where no memory is unwritten.
pub(super) fn with_body_clauses_written(
    state: ExecutionState,
    contains: &[ResourceSpec],
    assumptions: &PureFactContext,
) -> Option<ExecutionState> {
    if !state.holds_unwritten_objects() {
        return Some(state);
    }
    let children = evaluate_memory_children(state.clone(), contains, assumptions)?;
    let children = children.iter().flatten().filter_map(|(index, child)| {
        let segment = contains[*index].term().memory_segment()?;
        Some((segment, child.memory_range()?))
    });
    Some(call_initialization::open_body_initialization(
        state,
        children,
        false,
        assumptions,
    ))
}

/// Which written value of a contained clause an evaluation domain belongs
/// to: a declared resource's argument, or a memory segment's endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContainedValueSlot {
    Argument(usize),
    SegmentBase,
    SegmentStart,
    SegmentEnd,
}

/// The evaluation obligations of one written value of a contained clause:
/// the conditions under which it denotes a value at the instance's
/// arguments, and the loads it reads.
#[derive(Clone, Debug)]
pub struct ContainedValueDomain {
    pub clause: usize,
    pub slot: ContainedValueSlot,
    pub obligations: Vec<ProofObligation>,
}

/// The evaluation domains a `fold` of `composite` must establish for its
/// body's written values, evaluated at `state` from the compiled definition.
/// A held body's projection assumes these (its fold established them); a
/// fold owes them. A value with no defined evaluation owes `false`. Only the
/// domains are computed: the children themselves come from
/// [`lower_composite_resource_contained`], and no fact changes either.
pub fn composite_resource_contained_value_domains(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<ContainedValueDomain>, String> {
    let (definition, state) =
        bind_composite_resource_body(composite, definitions, state, assumptions)?;
    let assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        .defer_non_exact_loadability_obligations();
    let mut budget = ExecutionBudget::beside_live_state();
    let mut domains = Vec::new();
    let (_, members) = definition
        .selected_members(&state, &assumptions)
        .ok_or_else(|| {
            format!(
                "match `{}` on its enum constructor before folding its payload",
                definition.name()
            )
        })?;
    for (clause, contained) in members.iter().enumerate() {
        let mut values = Vec::new();
        match contained.term() {
            ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
                for (index, argument) in arguments.iter().enumerate() {
                    values.push((ContainedValueSlot::Argument(index), argument.clone()));
                }
            }
            ResourceTerm::Memory(segment) => {
                for (slot, expression) in [
                    (ContainedValueSlot::SegmentBase, &segment.base),
                    (ContainedValueSlot::SegmentStart, &segment.start),
                    (ContainedValueSlot::SegmentEnd, &segment.end),
                ] {
                    values.push((slot, SpecExpression::ProgramExpression(expression.clone())));
                }
            }
            _ => {}
        }
        for (slot, value) in values {
            let paths =
                crate::kernel::spec::evaluate_spec_expression_checked_paths_with_loop_entry(
                    &state,
                    &value,
                    Some(&state),
                    &assumptions,
                    &mut budget,
                )
                .map_err(|limit| {
                    format!(
                        "could not evaluate member {} of composite: {limit:?}",
                        clause + 1
                    )
                })?;
            let obligations = match paths.as_slice() {
                [] => vec![ProofObligation::evaluation_domain(
                    Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::constant(false),
                        true,
                    ),
                )],
                [path] => path.obligations.clone(),
                _ => continue,
            };
            if !obligations.is_empty() {
                domains.push(ContainedValueDomain {
                    clause,
                    slot,
                    obligations,
                });
            }
        }
    }
    Ok(domains)
}

/// `state` with `composite`'s compiled parameters and witnesses bound.
fn bind_composite_resource_body<'d>(
    composite: &Resource,
    definitions: &'d [CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(&'d CompositeResourceDefinition, ExecutionState), String> {
    let (definition, mut state) =
        bind_composite_resource_parameters(composite, definitions, state)?;
    let Resource::Composite { name, arguments } = composite else {
        unreachable!("the parameters were bound for a composite");
    };
    bind_composite_witness_values(
        definition,
        arguments,
        &mut state,
        WitnessedBody::Described,
        None,
        assumptions,
        None,
        None,
        None,
    )
    .ok_or_else(|| format!("could not bind resource `{name}` witnesses"))?;
    Ok((definition, state))
}

/// Private member invariants may read only their own body, even when the
/// ambient proof owns other memory. Otherwise opening one member after an
/// unrelated write could publish a false current invariant.
pub fn instantiate_private_member_body_facts(
    composite: &ResourceFact,
    definition: &CompositeResourceDefinition,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    let definitions = std::slice::from_ref(definition);
    let singleton = ResourceContext::new().unchecked_with_fact(composite.clone());
    let body = expand_composite_resource_fact(
        &singleton,
        composite,
        definitions,
        &state.program_point(),
        assumptions,
    )?;
    // Keep the caller's observation point and population state. Bind only this
    // definition's parameters and use only the private body as read authority.
    let mut fact_state = state.clone();
    fact_state.locals = LocalEnvironment::new();
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        fact_state,
        &body,
        &assumptions.clone().require_owned_expression_loads(),
        None,
    )
}

fn instantiate_composite_resource_facts_in_state(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: ExecutionState,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
    anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Option<InstantiatedCompositeResourceFacts> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = state.with_resource_context(resources.clone());
    state
        .locals
        .bind_resource_parameters(definition.parameters(), arguments)
        .ok()?;
    bind_composite_witness_values(
        definition,
        arguments,
        &mut state,
        WitnessedBody::Held,
        None,
        assumptions,
        None,
        anonymous_witnesses,
        None,
    )?;
    let mut result = Vec::new();
    let mut declared = Vec::new();
    let mut budget = ExecutionBudget::beside_live_state();
    let mut fact_assumptions = assumptions.clone();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    if !evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )? {
        return Some(InstantiatedCompositeResourceFacts {
            propositions: result,
            declared,
        });
    }
    // The facts may read any cell of the body.
    if !definition.facts().is_empty() {
        let (_, clauses) = definition.selected_members(&state, &evaluation_assumptions)?;
        state = with_body_clauses_written(state, clauses, &evaluation_assumptions)?;
    }
    let mut pending = definition.facts().iter().enumerate().collect::<Vec<_>>();
    while !pending.is_empty() {
        let mut next_pending = Vec::new();
        let mut made_progress = false;
        for (index, fact) in pending {
            let evaluation_assumptions = fact_assumptions
                .clone()
                .allow_symbolic_contract_loads()
                .prefer_symbolic_external_loads()
                // Opening a held composite assumes the body its fold established.
                .assume_entry_clause_spans()
                .assume_held_resource_domains();
            // Resource-definition loadability facts are symbolic summaries;
            // their owning range supplies the concrete validity check when
            // the resource is used. Do not turn an unconstrained summary
            // endpoint into a failed definition during population setup.
            let Ok(paths) = lower_spec_proposition_at_state_without_range_guards(
                &state,
                fact,
                None,
                &evaluation_assumptions,
                &mut budget,
            ) else {
                return None;
            };
            let [path] = paths.as_slice() else {
                next_pending.push((index, fact));
                continue;
            };
            if !path.obligations.iter().all(|obligation| {
                if required_obligation_is_exactly_discharged(
                    &fact_assumptions,
                    obligation.proposition(),
                ) {
                    return true;
                }
                let Proposition::MemoryLoadable {
                    memory: obligation_memory,
                    base,
                    bytes,
                    wide: false,
                    ..
                } = obligation.proposition()
                else {
                    return false;
                };
                memory_states_proven_equal_at_pointer(
                    obligation_memory,
                    state.memory(),
                    base,
                    &fact_assumptions,
                ) && bytes.as_const().is_some_and(|bytes| {
                    resource_context_has_read(resources, base, bytes, &fact_assumptions)
                })
            }) {
                next_pending.push((index, fact));
                continue;
            }
            for obligation in &path.obligations {
                fact_assumptions =
                    fact_assumptions.assume_proposition(obligation.proposition().clone());
            }
            for path_fact in &path.facts {
                let proposition = path_fact.proposition().clone();
                if !result.contains(&proposition) {
                    result.push(proposition.clone());
                }
                fact_assumptions = fact_assumptions.assume_proposition(proposition);
            }
            if !result.contains(&path.proposition) {
                result.push(path.proposition.clone());
            }
            declared.push((
                definition.fact_source_index(index)?,
                path.proposition.clone(),
            ));
            fact_assumptions = fact_assumptions.assume_proposition(path.proposition.clone());
            made_progress = true;
        }
        if !made_progress {
            return None;
        }
        pending = next_pending;
    }
    Some(InstantiatedCompositeResourceFacts {
        propositions: result,
        declared,
    })
}
