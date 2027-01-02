//! Consequences of holding a counted resource beside a separate frame.
use super::*;

impl ResourceFact {
    pub(super) fn zero_quantity_condition(&self) -> Option<StoredConditionTerm> {
        Some(
            StoredConditionTerm::written_machine_comparison_with_raw_reads(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    self.owned_quantity_stored()?.operand_view(),
                    MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
                ],
            ),
        )
    }
}

impl UnitFootprint {
    /// A stated separation from a nonempty required range rules out the
    /// unit even when the range itself is not held. Use the written root:
    /// every intervening parent on this path is already known to exist.
    pub(super) fn excluded_by_separation(
        &self,
        root: &Resource,
        definitions: &[CompositeResourceDefinition],
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> bool {
        if !assumptions.has_nonmemory_separations() {
            return false;
        }
        let root = root.described_in(definitions, &state.description());
        self.required.iter().any(|range| {
            crate::instrumentation::record_deterministic_work(1);
            if !range
                .known_constant_span(assumptions)
                .is_some_and(|(_, bytes)| bytes > 0)
            {
                return false;
            }
            let memory = Resource::Memory(range.clone());
            [(&root, &memory), (&memory, &root)]
                .into_iter()
                .any(|(left, right)| {
                    assumptions.contains_assumed_exact(&Proposition::ResourceSeparate {
                        left: Box::new(left.clone()),
                        right: Box::new(right.clone()),
                    })
                })
        })
    }

    /// A nonnegative count must be zero if even one unit would conflict.
    /// Incomplete footprints can supply evidence only through required bytes.
    pub(super) fn excluded_by(
        &self,
        frame: &ResourceContext,
        declared_views: Option<&entry_partition::DeclaredViews>,
        definitions: &[CompositeResourceDefinition],
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Result<bool, &'static str> {
        let required = self
            .required
            .iter()
            .cloned()
            .map(ResourceFact::own_memory)
            .collect::<Vec<_>>();
        excludes_unit(
            frame,
            declared_views,
            &required,
            definitions,
            state,
            assumptions,
        )
    }
}

/// A unit needs every byte in its footprint. Check flat owners with
/// the ordinary partition index and select a folded owner by block.
/// A definite overlap with retained ownership or a stable view excludes
/// the whole unit. A missing candidate proves no exclusion.
pub(super) fn excludes_unit(
    frame: &ResourceContext,
    declared_views: Option<&entry_partition::DeclaredViews>,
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
        let viewed = match declared_views {
            Some(views) => views.overlaps(range, assumptions),
            None => frame
                .intersecting_borrowed_view(range, assumptions)
                .is_some(),
        };
        if viewed {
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
