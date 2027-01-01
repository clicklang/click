//! Scoped interference on an invariant. The folded instance supplies the
//! identity and the footprint. Its child is exposed only for the selected
//! atomic call. Both the path and the cell must match when the scope ends.
use super::*;
use crate::kernel::{InstanceAccess, model_fields::MintId};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) struct SharedOpening {
    parent: InstanceId,
    child: InstanceId,
    performed: bool,
}

impl ExecutionState {
    /// The sample exposed at the input of the current atomic operation.
    /// Its post-state and a folded loan have no such input.
    pub fn shared_opening_sample(&self) -> Option<(InstanceId, MintId)> {
        let opening = self.shared_opening?;
        if opening.spent() {
            return None;
        }
        let cell = self.resources().owned_instance(opening.child)?;
        let introduction = cell.introduction()?;
        if introduction.minted_by != ModelMint::SharedOpening {
            return None;
        }
        Some((opening.child, introduction.mint_id?))
    }
}

impl SharedOpening {
    pub(super) fn perform(
        mut self,
        interface: &FunctionContractInterface,
        bindings: &ResourceBindings,
    ) -> Result<Self, &'static str> {
        if self.performed {
            return Err("only one atomic call is permitted in a shared opening");
        }
        let [input] = interface.resource_requires() else {
            return Err("a shared opening requires one atomic input");
        };
        if input.instance_access() != InstanceAccess::Atomic {
            return Err("the selected operation has no atomic guarantee");
        }
        if input
            .instance_identity()
            .and_then(|id| bindings.instance(id))
            != Some(self.child)
        {
            return Err("the atomic operation must use the opened invariant's cell");
        }
        self.performed = true;
        Ok(self)
    }

    pub(in crate::kernel) fn spent(self) -> bool {
        self.performed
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
    let [slot] = definition.children.as_slice() else {
        return Err("a shared invariant requires one cell".into());
    };
    let leaf = child_composite_definition(definition, definitions, slot)?;
    let schema = leaf
        .instance_field_schema()
        .ok_or("the shared cell has no model")?;
    let folded = ResourceFact::own(Resource::Instance(instance.clone()));
    let (support, _) = state
        .resources()
        .unique_owned_occurrence_for_fact(&folded)
        .ok_or("a shared opening requires the exact parent occurrence")?;
    let child = crate::kernel::model_fields::opened_child_identity(support, &slot.name)
        .ok_or("too many exposed child instances in this verification")?;
    // The fresh value is observable at the call's entry, on its supplied
    // child. The parent has no stable fields a proof could refer to.
    let site = ModelFieldMintSite {
        identity: child,
        minted_by: &ModelMint::SharedOpening,
        minted_at: state.program_point().id(),
        mint_id: MintId::next(),
    };
    let (fields, origins) = arbitrary_resource_instance_fields(schema, site, budget)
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
        Some(&[(slot.name.clone(), child)]),
    )?;
    result.state.record_mint(Some(site.mint_id), origins);
    result.state.shared_opening = Some(SharedOpening {
        parent: instance.identity(),
        child,
        performed: false,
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
    if opening.parent != instance.identity() || !opening.performed {
        return Err("a shared opening must contain one atomic call on its own cell".into());
    }
    state
        .check_shared_input(instance)
        .map_err(|_| "the selected shared loan is not live")?;
    let cell = state
        .resources()
        .owned_instance(opening.child)
        .ok_or("the atomic call must return the selected cell")?;
    // At entry we checked a single opaque child with Parent(0). Fold the
    // very same invariant at its updated value, including every body fact.
    let mut restored = instance.clone();
    restored.fields = cell.fields.clone();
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

/// A unit needs every byte in its footprint. Check flat owners with
/// the ordinary partition index and select a folded owner by block.
/// Only definite overlap with a positive owner implies a zero sample.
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
        if !definition.has_argument_direct_body() {
            return Err(UNKNOWN);
        }
        for held in
            checked_owned_memory_ranges(owner, definitions, state, assumptions).ok_or(UNKNOWN)?
        {
            if held.is_unnamed_footprint() {
                return Err(UNKNOWN);
            }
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
    }
    Ok(false)
}

/// Interference may supply a new owner even when the callee took no
/// corresponding input. Check its memory against the retained caller frame.
pub(super) fn check_returned_memory(
    frame: &ResourceContext,
    kept: &CallKeptOwnership,
    body: &mixed_return_resources::ConstructedReturnBody,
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
            && interface
                .composite_resource_definition(name)
                .is_some_and(CompositeResourceDefinition::has_argument_direct_body)
        {
            // A symbolic quantity can stay folded. Reserve the footprint of
            // one possible unit without granting access to any of its bytes.
            let ranges = checked_owned_memory_ranges(
                &piece,
                interface.composite_resource_definitions(),
                state,
                assumptions,
            )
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

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/shared_invariants.rs");
}
