//! Construct the partition asserted by a raw contract-entry section.

use super::*;

/// Two clauses of one contract may not permit use of the same mutex, whatever
/// contents each names. A context can hold several shares of a mutex, so this
/// reads the clauses.
fn refuse_a_mutex_used_twice(written: &[CheckedResourceFact]) -> Result<(), RuntimeError> {
    let mut used = BTreeSet::new();
    for clause in written {
        crate::instrumentation::record_deterministic_work(1);
        if let Resource::MutexUse(usage) = clause.fact.resource()
            && !used.insert(usage.mutex())
        {
            return Err(RuntimeError::DuplicateResource {
                resource: Box::new(clause.fact.clone()),
            });
        }
    }
    Ok(())
}

/// Elaborate the explicit raw section before publishing its entry hypothesis.
/// A declaration supplies descriptions, not held-body expansion evidence:
/// every written memory occurrence reaches admission, including duplicates.
/// The admitted entry retains its original folded storage and occurrence IDs.
/// Return the bounds on counts in the selected bodies beside that storage.
pub fn admit_declared_entry_resources(
    descriptions: ResourceContext,
    written: &[CheckedResourceFact],
    specs: &[ResourceSpec],
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Result<(ResourceContext, Vec<Proposition>), RuntimeError> {
    refuse_a_mutex_used_twice(written)?;
    // Borrow setup compares an authored view with the flat owners, and opens
    // a viewed resource one level for it. Deeper bodies are compared here.
    let deep_views = written
        .iter()
        .map(|input| &input.fact)
        .filter(|fact| fact.is_view() && views_a_nested_resource(fact, definitions))
        .cloned()
        .collect::<Vec<_>>();
    if deep_views.is_empty()
        && descriptions.storage.index.instances.is_empty()
        && descriptions.owned_composite_facts().is_empty()
    {
        // Flat clauses already use the section producer's indexed admission.
        return Ok((descriptions, Vec::new()));
    }
    // No unrelated caller frame participates in raw body evaluation.
    let state = state.clone().with_resource_context(descriptions.clone());
    // Retain the section producer's flat partition. Only newly elaborated
    // body descriptions need admission beside it; never readmit that prefix.
    let heads = descriptions
        .owned_non_memory_input_facts()
        .keys()
        .filter(|fact| {
            matches!(
                fact.resource(),
                Resource::Composite { .. } | Resource::Instance(_)
            )
        })
        .flat_map(|fact| descriptions.occurrences_for_fact(fact))
        .collect::<Vec<_>>();
    let mut frontier = descriptions.clone();
    for occurrence in heads {
        frontier = frontier
            .without_exact_representation_for_occurrence(occurrence)
            .expect("the producer selected an actual declared head");
    }
    let mut entry = EntryFootprint {
        written,
        specs,
        deep_views,
        conditional: Vec::new(),
        memory: Vec::new(),
        owned_leaves: Vec::new(),
    };
    let mut quantity_bounds = project_held_bodies(
        written.iter().map(|clause| &clause.fact),
        &state,
        definitions,
        assumptions,
        Some(&mut entry),
    )?;
    let EntryFootprint {
        deep_views,
        conditional,
        memory,
        mut owned_leaves,
        ..
    } = entry;
    if !owned_leaves.is_empty() {
        let authored = written
            .iter()
            .map(|input| &input.fact)
            .filter(|fact| fact.is_view());
        check_owner_view_overlap(
            &owned_leaves,
            authored,
            written,
            &state,
            definitions,
            assumptions,
        )?;
    }
    if !deep_views.is_empty() {
        // A held resource keeps what it views unchanged: `fold` stores a view
        // only when something does, and a call withholds the owner while the
        // resource is out. So no caller supplies an owner of it as well.
        owned_leaves.extend(
            written
                .iter()
                .enumerate()
                .filter(|(_, clause)| clause.fact.memory_own_range().is_some())
                .map(|(source, clause)| (clause.fact.clone(), source)),
        );
        check_owner_view_overlap(
            &owned_leaves,
            deep_views.iter(),
            written,
            &state,
            definitions,
            assumptions,
        )?;
    }
    let (partition, _) = frontier
        .install_established_partition(memory, assumptions)
        .map_err(resource_context_runtime_error)?;
    // All unconditional leaves are now present, regardless of clause order.
    // A conditional child contributed no bytes to this partition, so it
    // cannot exclude itself or a second conditional child.
    let declared_views = std::cell::LazyCell::new(|| DeclaredViews::new(written, assumptions));
    for (member, source) in conditional {
        if let Some(unit) =
            OwnedFootprintDerivation::new(definitions, &state, assumptions).unit_footprint(&member)
            && (quantity_exclusion::excludes_unit(
                &partition,
                declared_views.as_ref(),
                &unit.required,
                definitions,
                &state,
                assumptions,
            ) == Ok(true)
                || unit.excluded_by_separation(
                    written[source].fact.resource(),
                    definitions,
                    &state,
                    assumptions,
                ))
        {
            quantity_bounds.push(Proposition::condition_is(
                member.zero_quantity_condition().expect("owned count"),
                true,
            ));
        }
    }
    Ok((descriptions, quantity_bounds))
}

/// Borrow bindings are installed later. Index only written memory views,
/// before normalization can join adjacent clauses or add owner observations.
/// This index never supplies resources to the execution state.
pub(super) struct DeclaredViews(ResourceContext);

impl DeclaredViews {
    fn new(written: &[CheckedResourceFact], assumptions: &PureFactContext) -> Option<Self> {
        let mut views = written
            .iter()
            .filter_map(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                clause.fact.memory_view_range().map(|_| clause.fact.clone())
            })
            .peekable();
        views.peek()?;
        let index = ResourceContext::new_with_equalities(assumptions).unchecked_with_facts(views);
        Some(Self(index))
    }

    pub(super) fn overlaps(&self, range: &MemoryRange, assumptions: &PureFactContext) -> bool {
        self.0
            .intersecting_memory_view(range, assumptions)
            .is_some()
    }
}

/// Only raw entry descriptions need their leaves admitted. A framed
/// return already established separation, including the caller's frame.
struct EntryFootprint<'a> {
    written: &'a [CheckedResourceFact],
    specs: &'a [ResourceSpec],
    deep_views: Vec<ResourceFact>,
    conditional: Vec<(ResourceFact, usize)>,
    memory: Vec<ResourceFact>,
    owned_leaves: Vec<(ResourceFact, usize)>,
}

/// A folded owner can supply facts about a single unit, including its
/// named children, without materializing the combined quantities.
pub(super) fn folded_quantity_bounds(
    owner: &ResourceFact,
    outputs: &ResourceContext,
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Vec<Proposition> {
    let post = state.clone().with_resource_context(outputs.clone());
    // A body that cannot be read until an explicit opening contributes
    // no implicit facts. Its ownership is unchanged.
    project_held_bodies(
        std::iter::once(owner),
        &post,
        definitions,
        assumptions,
        None,
    )
    .unwrap_or_default()
}

/// Follow only selected, active owners. Keep each clause's bound before
/// normalization, even when equal heads would be combined.
fn project_held_bodies<'a>(
    roots: impl DoubleEndedIterator<Item = &'a ResourceFact> + ExactSizeIterator,
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
    mut entry: Option<&mut EntryFootprint<'_>>,
) -> Result<Vec<Proposition>, RuntimeError> {
    let body_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        .project_held_resource_body();
    enum Work {
        Clause(ResourceFact, bool, usize, Naming),
        EndBody(String),
    }
    /// Whether a clause is read through a hidden name some body binds. Such a
    /// name is chosen here, so its ranges are not part of the raw partition.
    #[derive(Clone, Copy, PartialEq)]
    enum Naming {
        Written,
        ThroughWitness,
    }
    // Keep the original heads: normalization may already have joined two
    // identical written clauses into one stored head with quantity two.
    let mut pending = roots
        .enumerate()
        .rev()
        .filter(|(_, fact)| {
            fact.is_own()
                && matches!(
                    fact.resource(),
                    Resource::Composite { .. } | Resource::Instance(_)
                )
        })
        .map(|(source, fact)| Work::Clause(fact.clone(), false, source, Naming::Written))
        .collect::<Vec<_>>();
    let mut active = BTreeSet::new();
    let mut quantity_bounds = Vec::new();
    while let Some(work) = pending.pop() {
        let (fact, inherited_multiple, source, naming) = match work {
            Work::EndBody(name) => {
                active.remove(&name);
                continue;
            }
            Work::Clause(fact, multiple, source, naming) => (fact, multiple, source, naming),
        };
        crate::instrumentation::record_deterministic_work(1);
        if fact.is_view() {
            if let Some(entry) = entry.as_deref_mut() {
                entry.deep_views.push(fact);
            }
            continue;
        }
        if !fact.has_proven_positive_quantity(assumptions) {
            // A unit of a counted owner implies all its mandatory storage.
            // Keep only the first undecided count along a path. Below it
            // there is no evidence that any nested clause is active.
            if naming == Naming::Written
                && let Some(entry) = entry.as_deref_mut()
                && matches!(fact.resource(), Resource::Composite { .. })
                && fact.owned_quantity().is_none()
                && !fact.has_proven_zero_quantity(assumptions)
            {
                entry.conditional.push((fact, source));
            }
            continue;
        }
        let multiple = inherited_multiple
            || entry.is_some()
                && fact.owned_quantity_stored().is_some_and(|quantity| {
                    crate::kernel::quantity_comparison_holds_views(
                        assumptions,
                        MachineIntegerType::Int32,
                        CompareRelation::GreaterThan,
                        [
                            quantity.operand_view(),
                            MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(
                                1,
                            )),
                        ],
                    )
                });
        let name = match fact.resource() {
            Resource::Memory(range) => {
                let Some(entry) = entry.as_deref_mut() else {
                    continue;
                };
                let format = if range.has_wide_bounds() {
                    MachineIntegerType::UInt64
                } else {
                    MachineIntegerType::Int32
                };
                let (start, end) = range.retained_bounds();
                // Units that hide a pointer may each hide another one.
                if multiple
                    && naming == Naming::Written
                    && range.element_width() > 0
                    && crate::kernel::quantity_comparison_holds_views(
                        assumptions,
                        format,
                        CompareRelation::LessThan,
                        [start.operand_view(), end.operand_view()],
                    )
                {
                    return Err(RuntimeError::OverlappingOwnedMemoryResources {
                        left: Box::new(range.clone()),
                        right: Box::new(range.clone()),
                    });
                }
                entry.owned_leaves.push((fact.clone(), source));
                if naming == Naming::Written {
                    entry.memory.push(fact);
                }
                continue;
            }
            Resource::Instance(instance) => instance.name(),
            Resource::Composite { name, .. } => name,
            _ => continue,
        };
        if active.contains(name) {
            // Retain a recursive tail as its own asserted resource. A raw
            // declaration never supplies an infinitely unfolded frontier.
            continue;
        }
        let index = definitions
            .binary_search_by(|definition| {
                crate::instrumentation::record_deterministic_work(1);
                definition.name().cmp(name)
            })
            .map_err(|_| {
                RuntimeError::FunctionContract("entry resource has no declared body".into())
            })?;
        let definition = &definitions[index];
        // A return projects no private witness and needs no hidden ranges.
        if entry.is_none() && !definition.witnesses().is_empty() {
            continue;
        }
        let mut evaluation = match fact.resource() {
            Resource::Instance(instance) => {
                instance_body_evaluation(state, instance, definition)
                    .map_err(|message| RuntimeError::FunctionContract(message.into()))?
            }
            Resource::Composite { arguments, .. } => {
                if definition.has_model_fields() {
                    // A field-bearing body has no native frontier until its
                    // own opening supplies those values.
                    continue;
                }
                let mut evaluation = ExecutionState::at_point(&state.program_point())
                    .with_resource_context(state.resources().clone());
                if arguments.len() != definition.parameters().len() {
                    return Err(RuntimeError::TypeMismatch);
                }
                for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
                    let value = argument
                        .as_program_value()
                        .ok_or(RuntimeError::TypeMismatch)?;
                    evaluation.locals.set_typed(
                        parameter.binding_name().clone(),
                        value.clone(),
                        parameter.program_type(),
                    );
                }
                if !definition.witnesses.is_empty()
                    && bind_composite_witnesses(
                        definition,
                        &arguments.native_values(),
                        &mut evaluation,
                        &body_assumptions,
                    )
                    .is_none()
                {
                    continue;
                }
                evaluation
            }
            _ => unreachable!(),
        };
        let (contains, model_facts) = if let Resource::Instance(instance) = fact.resource()
            && definition.matched.is_some()
        {
            let Ok((arm, constructor)) =
                selected_instance_match_arm(instance, definition, definitions, assumptions)
            else {
                // Keep an undecided arm conditional; never union exclusive arms.
                continue;
            };
            let AlgebraicTermNode::Constructor { fields, .. } = constructor.node else {
                unreachable!("selected_instance_match_arm returns a constructor");
            };
            if fields
                .iter()
                .any(|field| field.as_program_value().is_none())
            {
                continue;
            }
            for (name, value) in arm.bindings.iter().zip(&fields) {
                let value = value.as_program_value().expect("native fields above");
                let ty = value.program_type();
                evaluation.locals.set_typed(name.clone(), value.clone(), ty);
            }
            (arm.contains.as_slice(), &arm.facts)
        } else {
            let Some((_, members)) = definition.selected_members(&evaluation, &body_assumptions)
            else {
                continue;
            };
            (members, &definition.facts)
        };
        let mut budget = ExecutionBudget::beside_live_state();
        if evaluate_composite_resource_body_condition(
            definition,
            &evaluation,
            &body_assumptions,
            &mut budget,
        ) != Some(true)
        {
            continue;
        }
        // A shared root reserves every fixed child below. Its sampled
        // payload belongs to an opening, never to the entry partition.
        // This keeps aliases between children and with other inputs visible.
        let shared_root = entry
            .as_ref()
            .and_then(|entry| {
                entry.written[source]
                    .section_index
                    .and_then(|index| entry.specs.get(index))
            })
            .is_some_and(|spec| {
                spec.instance_access() == crate::kernel::InstanceAccess::Shared
                    && spec.contained_definition_name() == Some(name)
            });
        let contains = if shared_root { &[][..] } else { contains };
        let clauses = contains
            .iter()
            .filter(|clause| {
                matches!(
                    clause.term(),
                    ResourceTerm::Memory(_) | ResourceTerm::Composite { .. }
                ) || matches!(clause.quantity(), ResourceQuantity::Count(_))
            })
            .cloned()
            .collect::<Vec<_>>();
        let naming = if matches!(fact.resource(), Resource::Composite { .. })
            && !definition.witnesses.is_empty()
        {
            Naming::ThroughWitness
        } else {
            naming
        };
        // Evaluate written occurrences together, without normalization.
        let quantity_context =
            held_quantity_context(&evaluation, &clauses, model_facts, &body_assumptions);
        let children = evaluate_resource_clauses_against_whole_section(
            &evaluation,
            &evaluation,
            &clauses,
            &[],
            &quantity_context,
            &mut budget,
        )
        .map_err(|limit| {
            RuntimeError::FunctionContract(format!(
                "declared entry body stopped at {}",
                limit.describe(),
            ))
        })?;
        let children = match children {
            Ok(children) => children,
            // The name chosen here may not show what the body needs. Its own
            // opening reports that.
            Err(_) if naming == Naming::ThroughWitness => continue,
            Err(error) => return Err(error),
        };
        active.insert(name.to_owned());
        pending.push(Work::EndBody(name.to_owned()));
        // Named children are stored separately from the body's clauses.
        // Visit their footprints under the same written occurrence without
        // publishing the child or giving the caller access to its fields.
        if let Resource::Instance(parent) = fact.resource()
            && definition.matched.is_none()
        {
            for child in &definition.children {
                if let Some(instance) =
                    unmatched_body_child(parent, child, definitions, &evaluation, &body_assumptions)
                {
                    pending.push(Work::Clause(
                        ResourceFact::own(Resource::Instance(instance)),
                        multiple,
                        source,
                        naming,
                    ));
                }
            }
        }
        for child in children.into_iter().rev() {
            // The *parent* is held, so this count is nonnegative even if the
            // child has no units. Only a positive count opens the child above.
            // Keep private witnesses local to their own opening.
            if naming == Naming::Written
                && let Some(bound) = child.fact.symbolic_quantity_bound()
            {
                quantity_bounds.push(bound);
            }
            pending.push(Work::Clause(child.fact, multiple, source, naming));
        }
    }
    Ok(quantity_bounds)
}

/// Whether `fact` is a resource whose body holds another resource.
fn views_a_nested_resource(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    let Resource::Composite { name, .. } = fact.resource() else {
        return false;
    };
    definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .is_ok_and(|index| {
            definitions[index]
                .referenced_family_names()
                .next()
                .is_some()
        })
}

/// Compare views, authored or kept inside an owned input, with checked memory
/// of the written owners. An observation published by an owner is neither.
fn check_owner_view_overlap<'a>(
    owned_leaves: &[(ResourceFact, usize)],
    views: impl Iterator<Item = &'a ResourceFact>,
    written: &[CheckedResourceFact],
    state: &ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Result<(), RuntimeError> {
    for input in views {
        let expanded;
        let viewed = if matches!(input.resource(), Resource::Composite { .. }) {
            let head = ResourceContext::new_with_equalities(assumptions)
                .unchecked_with_fact(input.clone());
            let Some(body) = expand_all_composite_resource_facts(
                &head,
                definitions,
                &state.program_point(),
                assumptions,
            ) else {
                // An opaque view can still go through ordinary borrow setup.
                continue;
            };
            expanded = body;
            expanded.facts()
        } else {
            std::slice::from_ref(input)
        };
        for range in viewed.iter().filter_map(ResourceFact::memory_view_range) {
            for (owner, source) in owned_leaves {
                let Some(owned_range) = owner.memory_own_range() else {
                    continue;
                };
                if crate::kernel::primitives::contract_entry_memory_overlap(
                    owned_range,
                    range,
                    assumptions,
                ) {
                    return Err(RuntimeError::OverlappingContractInputView {
                        owned: Box::new(written[*source].fact.clone()),
                        viewed: Box::new(input.clone()),
                    });
                }
            }
        }
    }
    Ok(())
}
