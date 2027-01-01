//! A shared opening exposes one fresh invariant model. The ordinary
//! instance rewrite projects its fields into the named children. One
//! atomic call may update a selected child before the whole model is folded.
use super::*;
use crate::kernel::{InstanceAccess, model_fields::MintId};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) struct SharedOpening {
    parent: InstanceId,
    /// Slot of the child used by the atomic operation, once performed.
    updated: Option<usize>,
}

impl ExecutionState {
    /// The whole sample is named at the atomic call's entry. This includes
    /// fields that are not projections of the selected child.
    pub fn shared_opening_sample(&self) -> Option<(InstanceId, MintId)> {
        let opening = self.shared_opening?;
        if opening.spent() {
            return None;
        }
        let instance = self.opened_resource_at_path(opening.parent, &[])?;
        Some((opening.parent, instance.introduction()?.mint_id?))
    }
}

impl SharedOpening {
    pub(super) fn perform(
        mut self,
        resources: &ResourceContext,
        interface: &FunctionContractInterface,
        bindings: &ResourceBindings,
    ) -> Result<Self, &'static str> {
        if self.spent() {
            return Err("only one atomic call is permitted in a shared opening");
        }
        let [input] = interface.resource_requires() else {
            return Err("a shared opening requires one atomic input");
        };
        if input.instance_access() != InstanceAccess::Atomic {
            return Err("the selected operation has no atomic guarantee");
        }
        let Some(InstanceConsumption::Opened { child_slots, .. }) =
            resources.instance_consumption(self.parent)
        else {
            return Err("the shared invariant has no retained opening");
        };
        crate::instrumentation::record_deterministic_work(1);
        let slot = input
            .instance_identity()
            .and_then(|id| bindings.instance(id))
            .and_then(|child| child_slots.get(&child))
            .ok_or("the atomic operation must use the opened invariant's cell")?;
        self.updated = Some(*slot);
        Ok(self)
    }

    pub(in crate::kernel) fn spent(self) -> bool {
        self.updated.is_some()
    }
}

pub(in crate::kernel) fn open_shared_instance(
    state: &ExecutionState,
    instance: &ResourceInstance,
    definition: &CompositeResourceDefinition,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> Result<ResourceInstanceRewriteResult, ResourceRewriteRefusal> {
    if state.shared_opening.is_some() {
        return Err("a shared opening cannot contain another opening".into());
    }
    state
        .check_shared_input(instance)
        .map_err(|_| "the selected shared loan is not live")?;
    definition.check_shared_model(definitions)?;
    // The invariant supplies the schema, independently of the operation
    // that will run. Every field, including an untouched sibling, is fresh.
    let site = ModelFieldMintSite {
        identity: instance.identity(),
        minted_by: &ModelMint::SharedOpening,
        minted_at: state.program_point().id(),
        mint_id: MintId::next(),
    };
    let (fields, origins) = arbitrary_resource_instance_fields(instance.schema(), site, budget)
        .map_err(|_| "could not allocate a fresh model for this shared opening")?;
    let mut fresh = instance.clone().introduced(site.introduction());
    fresh.fields = fields;
    let marker = definition
        .contains
        .iter()
        .any(|spec| match spec.term() {
            ResourceTerm::Memory(_) => true,
            ResourceTerm::Composite { name, .. } => has_storage(name, definitions),
            _ => false,
        })
        .then(|| budget.allocate_kernel_variable())
        .transpose()
        .map_err(|_| "could not allocate a fresh shared memory version")?;
    let mut result = rewrite_resource_instance_selecting_children_unspelled(
        state,
        instance,
        definition,
        definitions,
        assumptions,
        InstanceBodyOperation::OpenShared(&fresh, marker),
        None,
    )?;
    result.state.record_mint(Some(site.mint_id), origins);
    result.state.shared_opening = Some(SharedOpening {
        parent: instance.identity(),
        updated: None,
    });
    Ok(result)
}

pub(in crate::kernel) fn close_shared_instance(
    state: &ExecutionState,
    instance: &ResourceInstance,
    definition: &CompositeResourceDefinition,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Result<ResourceInstanceRewriteResult, ResourceRewriteRefusal> {
    let Some(opening) = state.shared_opening else {
        return Err("the shared invariant is not open".into());
    };
    let Some(slot) = opening
        .updated
        .filter(|_| opening.parent == instance.identity())
        .and_then(|index| definition.children.get(index))
    else {
        return Err("a shared opening must contain one atomic call on its own cell".into());
    };
    state
        .check_shared_input(instance)
        .map_err(|_| "the selected shared loan is not live")?;
    let Some(InstanceConsumption::Opened {
        instance: sample,
        children,
        ..
    }) = state.resources().instance_consumption(opening.parent)
    else {
        return Err("the shared invariant has no retained opening".into());
    };
    let child = children
        .get(&slot.name)
        .and_then(|id| state.resources().owned_instance(*id))
        .ok_or("the atomic call must return the selected cell")?;
    // Update only fields supplied by the operated child. Every other
    // field keeps this opening's fresh value. The ordinary fold checks
    // all child equations, ownership and facts against the proposed model.
    let mut fields = (0..sample.fields().len())
        .map(|index| sample.fields().stored_field(index).expect("sample field"))
        .collect::<Vec<_>>();
    for (field, source) in slot.field_bindings.iter().enumerate() {
        let ResourceChildField::Parent(index) = source else {
            return Err("invalid shared child field binding".into());
        };
        *fields.get_mut(*index).ok_or("invalid shared model field")? = child
            .fields()
            .stored_field(field)
            .ok_or("missing shared child field")?;
    }
    let mut restored = instance.clone();
    restored.fields = ResourceFieldValues::from_stored(fields);
    let mut result = rewrite_resource_instance_selecting_children_unspelled(
        state,
        &restored,
        definition,
        definitions,
        assumptions,
        InstanceBodyOperation::CloseShared,
        None,
    )?;
    result.state.shared_opening = None;
    Ok(result)
}

pub(super) fn has_storage(name: &str, definitions: &[CompositeResourceDefinition]) -> bool {
    resource_definition(definitions, name).is_none_or(|definition| !definition.has_empty_body())
}

/// Collect exclusions before forgetting memory. Several clauses may
/// depend on the same sample, so evidence that excludes one unit can
/// resolve another clause, regardless of declaration order.
pub(super) fn refresh_memory(
    state: &ExecutionState,
    body: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    marker: Variable,
    assumptions: &mut PureFactContext,
    facts: &mut Vec<Proposition>,
) -> Result<ExecutionState, ResourceRewriteRefusal> {
    let zero = KernelTerm::int32_literal(0);
    let mut exposed = Vec::new();
    for member in body.facts() {
        crate::instrumentation::record_deterministic_work(1);
        let empty = if let Some(range) = member.memory_own_range() {
            if range.is_empty_under(assumptions) {
                continue;
            }
            // A nonempty range owns its first element, at the declared
            // start and width. Its endpoint may depend on the sample.
            let start = range.start_pointer();
            let width = range.element_width();
            let first = MemoryRange::object(start.clone(), crate::kernel::LayoutSize::Bytes(width));
            if state
                .resources
                .memory_write_range(&start, width, assumptions)
                .is_none()
                && state
                    .resources
                    .intersecting_borrowed_view(&first, assumptions)
                    .is_none()
            {
                exposed.push((member, vec![range.clone()], None));
                continue;
            }
            if let Some((start, end)) = range.wide_bound_operands() {
                StoredConditionTerm::word64_equal_views([start, end])
            } else {
                StoredConditionTerm::word32_compare_views(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [range.start_operand(), range.end_operand()],
                )
            }
        } else if let Resource::Composite { name, .. } = member.resource() {
            if !has_storage(name, definitions) || member.has_proven_zero_quantity(assumptions) {
                continue;
            }
            let count = member
                .owned_quantity_stored()
                .ok_or("a shared member must be owned")?;
            let footprint = OwnedFootprintDerivation::new(definitions, state, assumptions)
                .unit_footprint(member)
                .ok_or("unknown shared member")?;
            let ranges = &footprint.required;
            // A separate owner or stable view excludes a simultaneous
            // owner of the same bytes. A possibly empty unit cannot.
            let held = (state.resources.holds_as_member(member.resource())
                || state
                    .borrow_bindings()
                    .select_bound_view(
                        &ResourceFact::View(member.resource().clone()),
                        state.resources(),
                        assumptions,
                    )
                    .is_some())
                && ranges.iter().any(|range| {
                    range
                        .known_constant_span(assumptions)
                        .is_some_and(|(_, bytes)| bytes > 0)
                });
            if !held {
                let frontier = ranges
                    .iter()
                    .cloned()
                    .map(ResourceFact::own_memory)
                    .collect::<Vec<_>>();
                let excluded =
                    excludes_unit(&state.resources, &frontier, definitions, state, assumptions);
                if excluded != Ok(true) {
                    exposed.push((member, footprint.possible_writes(), excluded.err()));
                    continue;
                }
            }
            StoredConditionTerm::word32_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [count.operand_view(), MachineOperandView::Shared(&zero)],
            )
        } else {
            continue;
        };
        let fact = Proposition::condition_is(empty, true);
        *assumptions = assumptions.clone().assume_proposition(fact.clone());
        facts.push(fact);
    }
    let mut ranges = Vec::new();
    for (member, projected, refusal) in exposed {
        if member.has_proven_zero_quantity(assumptions) {
            continue;
        }
        if let Some(message) = refusal {
            return Err(message.into());
        }
        ranges.extend(
            projected
                .into_iter()
                .filter(|range| !range.is_empty_under(assumptions)),
        );
    }
    if ranges.is_empty() {
        return Ok(state.clone());
    }
    // The caller retains its own cells across interference, just as
    // across a call. Keep only the flat permissions here. Opening the
    // folded loan itself as a retained owner would preserve stale data.
    let kept = CallKeptOwnership::new(
        state.resources().clone(),
        CallKeptRanges::new(ResourceContext::new(), Vec::new(), None),
        assumptions,
    );
    let kept = if ranges.iter().any(MemoryRange::is_unnamed_footprint) {
        kept.keeping_cells()
    } else {
        kept
    };
    let memory =
        state
            .memory()
            .clone()
            .with_call_memory_havoc(marker, &ranges, assumptions, Some(&kept));
    Ok(state.clone().with_memory(memory))
}

/// A unit needs every byte in its footprint. Check flat owners with
/// the ordinary partition index and select a folded owner by block.
/// A definite overlap with retained ownership or a stable view excludes
/// the whole unit. A missing candidate proves no exclusion.
pub(super) fn excludes_unit(
    frame: &ResourceContext,
    memory: &[ResourceFact],
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<bool, &'static str> {
    const UNKNOWN: &str = "cannot establish separation of shared memory";
    if frame
        .checked_frontier_boundary_conflict(memory, assumptions)
        .map_err(|_| UNKNOWN)?
        .is_some()
    {
        return Ok(true);
    }
    for range in memory.iter().filter_map(ResourceFact::memory_own_range) {
        if range.is_unnamed_footprint() {
            return Err(UNKNOWN);
        }
        if frame
            .intersecting_borrowed_view(range, assumptions)
            .is_some()
        {
            return Ok(true);
        }
        let Some(owner) = frame.sole_folded_owner_in_block(&range.base().base)? else {
            continue;
        };
        if owner.has_proven_zero_quantity(assumptions) {
            continue;
        }
        // A conditional or recursive footprint can overestimate the
        // bytes actually owned. It cannot justify an empty sample.
        let Resource::Composite { name, .. } = owner.resource() else {
            return Err(UNKNOWN);
        };
        let definition = resource_definition(definitions, name).ok_or(UNKNOWN)?;
        if definition.has_empty_body() {
            continue;
        }
        let footprint = OwnedFootprintDerivation::new(definitions, state, assumptions)
            .unit_footprint(owner)
            .ok_or(UNKNOWN)?;
        for held in footprint.required {
            if crate::kernel::primitives::contract_entry_memory_overlap(&held, range, assumptions) {
                return owner
                    .has_proven_positive_quantity(assumptions)
                    .then_some(true)
                    .ok_or(UNKNOWN);
            }
            if !held.base().blocks_proven_distinct(range.base())
                && !candidate_memory_ranges_proven_separate(&held, range, assumptions)
            {
                return Err(UNKNOWN);
            }
        }
        if !footprint.complete {
            return Err(UNKNOWN);
        }
    }
    Ok(false)
}

/// Interference may supply a new owner even when the callee took no
/// corresponding input. Check its memory against the retained caller frame.
pub(super) fn check_returned_memory(
    frame: &ResourceContext,
    kept: &CallKeptOwnership,
    body: &mixed_return_resources::ConstructedReturnBody,
    composition: ReturnResourceComposition<'_>,
    interface: &FunctionContractInterface,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(), RuntimeError> {
    let mut memory = Vec::new();
    for piece in body.escrow_boundary() {
        if piece.memory_own_range().is_some() {
            memory.push(piece);
        } else if let Resource::Composite { name, .. } = piece.resource()
            && !piece.has_proven_zero_quantity(assumptions)
            && has_storage(name, interface.composite_resource_definitions())
        {
            // A frame rule supplies separation for the folded remainder.
            // Check the visible boundary, including the required bytes of
            // a possible unit whose quantity is symbolic. A description
            // alone still needs a bound on every byte it might return.
            let projection = OwnedFootprintDerivation::new(
                interface.composite_resource_definitions(),
                state,
                assumptions,
            );
            let ranges = if composition.frames_outputs() {
                projection.unit_footprint(&piece).map(|unit| unit.required)
            } else {
                projection.derive(&piece)
            }
            .ok_or_else(|| {
                RuntimeError::FunctionContract("unknown shared return footprint".into())
            })?;
            memory.extend(ranges.into_iter().map(ResourceFact::own_memory));
        }
    }
    if excludes_unit(
        frame,
        &memory,
        interface.composite_resource_definitions(),
        state,
        assumptions,
    )
    .map_err(|message| RuntimeError::FunctionContract(message.into()))?
        || memory
            .iter()
            .filter_map(ResourceFact::memory_own_range)
            .any(|range| {
                kept.member_holding(&range.start_pointer(), range.element_width(), assumptions)
                    .is_some()
            })
    {
        return Err(RuntimeError::FunctionContract(
            "a shared call cannot produce memory still held by its caller".into(),
        ));
    }
    Ok(())
}

/// A transferred payload needs a count when the ordinary return checker
/// projects its body. Prepare its exact clause once. The body still has to
/// supply the folded head and no authority fact is added to the partition.
pub(super) fn prepare_controls(
    entry: &ExecutionState,
    post: &ExecutionState,
    application: Option<(&ExecutionState, &FunctionResourceTransfer)>,
    interface: &FunctionContractInterface,
    prepared: &mut Vec<Option<ResourceFact>>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<ExecutionState, RuntimeError>> {
    let controls = &interface
        .resource_transfer_rule
        .acquired_members
        .shared_controls;
    if controls.is_empty() {
        return Ok(Ok(post.clone()));
    }
    let mut outputs = Vec::new();
    for (index, spec) in interface.resource_ensures().iter().enumerate() {
        if !matches!(spec.term(), ResourceTerm::Composite {name,..} if controls.contains(name)) {
            continue;
        }
        let fact = match evaluate_function_resource_spec_with_entry(
            entry,
            post,
            spec,
            assumptions,
            budget,
        )? {
            Ok(fact) => fact,
            Err(error) => return Ok(Err(error)),
        };
        prepared.resize(interface.resource_ensures().len(), None);
        prepared[index] = Some(fact.clone());
        outputs.push(fact);
    }
    Ok(transfer_controls(
        post,
        application,
        outputs,
        interface,
        assumptions,
    ))
}

/// A deposit leaves the ledger with the caller but no exposed authority.
/// An acquisition starts with an unknown total and only retained members.
fn transfer_controls(
    post: &ExecutionState,
    application: Option<(&ExecutionState, &FunctionResourceTransfer)>,
    outputs: Vec<ResourceFact>,
    interface: &FunctionContractInterface,
    assumptions: &PureFactContext,
) -> Result<ExecutionState, RuntimeError> {
    let controls = &interface
        .resource_transfer_rule
        .acquired_members
        .shared_controls;
    let mut next = post.clone();
    let failure = |reason| {
        RuntimeError::FunctionContract(format!("shared control transfer refused: {reason}"))
    };
    let Some(mut events) = post.population_effects.creation.clone() else {
        return Ok(next);
    };
    if let Some((caller, transfer)) = application {
        let origin = caller
            .population_effects
            .creation
            .as_ref()
            .ok_or_else(|| RuntimeError::FunctionContract("missing caller ledger".into()))?;
        for input in &transfer.consumed_inputs {
            let Resource::Composite { name, .. } = input.fact.resource() else {
                continue;
            };
            if !controls.contains(name) {
                continue;
            }
            let definition = interface
                .composite_resource_definition(name)
                .expect("compiled control");
            let (_, descriptions) = caller
                .evaluate_authority_wrapper(&input.fact, definition, assumptions)
                .map_err(RuntimeError::FunctionContract)?;
            for description in descriptions {
                events = events
                    .transfer_call_fact(&events, origin, &description, true)
                    .map_err(failure)?
                    .deposit_shared_control(&description);
            }
        }
    }
    for fact in outputs {
        let Resource::Composite { name, .. } = fact.resource() else {
            continue;
        };
        let definition = interface
            .composite_resource_definition(name)
            .expect("compiled control");
        let (_, descriptions) = post
            .evaluate_authority_wrapper(&fact, definition, assumptions)
            .map_err(RuntimeError::FunctionContract)?;
        for description in descriptions {
            if events.recognizes_population_authority(&description) {
                if let Some((caller, _)) = application {
                    let origin = caller
                        .population_effects
                        .creation
                        .as_ref()
                        .expect("checked caller");
                    events = events
                        .reacquire_shared_control(origin, &description, caller.program_point().id())
                        .map_err(failure)?;
                    continue;
                }
                // Reconstructing a checked body outcome can encounter the
                // same imported ledger. It must still own that exact head.
                if events.owns_population_authority(&description)
                    && post
                        .resources()
                        .owns_exact_unit(fact.resource(), assumptions)
                {
                    continue;
                }
                return Err(RuntimeError::FunctionContract(
                    "cannot reuse a previously observed population on acquisition".into(),
                ));
            }
            let member = Resource::Composite {
                name: description.family().to_owned(),
                arguments: description.arguments().clone(),
            };
            let retained = application.map_or(post.resources(), |(_, transfer)| {
                &transfer.caller_resources_after_requirements
            });
            let owned = retained
                .exact_resource_facts(&member)
                .into_iter()
                .filter_map(|fact| fact.owned_quantity())
                .try_fold(0u32, u32::checked_add)
                .ok_or_else(|| {
                    RuntimeError::FunctionContract("shared member quantity overflow".into())
                })?;
            events = events
                .import_acquired_control_population(
                    &description,
                    owned,
                    application.and_then(|(caller, _)| caller.program_point().id()),
                )
                .map_err(failure)?;
            if owned > 0
                && let Some((caller, _)) = application
            {
                let origin = caller
                    .population_effects
                    .creation
                    .as_ref()
                    .expect("checked caller");
                events = events
                    .transfer_call_fact_quantity(
                        &events,
                        origin,
                        &description,
                        false,
                        &KernelTerm::int32_literal(owned),
                        assumptions,
                    )
                    .map_err(failure)?;
            }
        }
    }
    Arc::make_mut(&mut next.population_effects).creation = Some(events);
    Ok(next)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/shared_invariants.rs");
}
