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

/// A unit needs every byte in its footprint. Check flat owners with
/// the partition index and folded owners by their contained bytes.
/// A definite overlap with retained ownership or a stable view excludes
/// the whole unit. A missing candidate proves no exclusion.
pub(super) fn excludes_unit(
    frame: &ResourceContext,
    declared_views: Option<&entry_partition::DeclaredViews>,
    memory: &[MemoryRange],
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<bool, &'static str> {
    const UNKNOWN: &str = "cannot establish separation of shared memory";
    // A missing separation proof is not evidence of overlap. Keep looking
    // for a definite witness among the remaining required ranges.
    let mut result = Ok(false);
    for range in memory {
        if range.is_unnamed_footprint() {
            result = Err(UNKNOWN);
            continue;
        }
        let viewed = match declared_views {
            Some(views) => views.overlaps(range, assumptions),
            None => frame
                .intersecting_borrowed_view(range, assumptions)
                .is_some(),
        };
        if viewed || assumptions.held_container_overlaps(frame, range) {
            return Ok(true);
        }
        match frame.checked_frontier_boundary_conflict(
            &[ResourceFact::own_memory(range.clone())],
            assumptions,
        ) {
            Ok(Some(_)) => return Ok(true),
            Ok(None) => {}
            Err(_) => result = Err(UNKNOWN),
        }
    }
    // A lone owner can also supply a footprint without an explicit
    // containment. Ambiguity here still cannot certify disjointness.
    for range in memory {
        if range.is_unnamed_footprint() {
            continue;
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
        if owner.has_proven_positive_quantity(assumptions)
            && required_overlap(
                &footprint.required,
                std::slice::from_ref(range),
                assumptions,
            )
        {
            return Ok(true);
        }
        if !footprint.complete
            || footprint.required.iter().any(|held| {
                !held.base().blocks_proven_distinct(range.base())
                    && !candidate_memory_ranges_proven_separate(held, range, assumptions)
            })
        {
            result = Err(UNKNOWN);
        }
    }
    result
}

impl UnitFootprint {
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
        separated_peer(&root, assumptions).is_some_and(|peer| {
            excluded_by_separation(
                &self.required,
                &root,
                peer,
                definitions,
                Some(state),
                assumptions,
            )
        })
    }
}

/// An explicit separation with this root supplies the other side of a
/// one-guard exclusion. Select one witness, never enumerate its neighbours.
pub(in crate::kernel) fn separated_peer<'a>(
    root: &Resource,
    facts: &'a PureFactContext,
) -> Option<&'a Resource> {
    let premise = facts.footprint_separations(root).next()?;
    let Proposition::ResourceSeparate { left, right } = premise else {
        return None;
    };
    facts
        .contains_assumed_exact(premise)
        .then_some(if left.as_ref() == root { right } else { left })
}

/// Only mandatory bytes can witness a conflict. The descriptor of a
/// historical or hidden child cannot be expanded in the current state.
pub(in crate::kernel) fn required_ranges(
    part: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Option<Vec<MemoryRange>> {
    match part {
        Resource::Memory(range) => Some(vec![range.clone()]),
        Resource::Composite { name, .. }
            if part.moment().is_none()
                && !CompositeResourceDefinition::named_hides_pointer(definitions, name) =>
        {
            OwnedFootprintDerivation::new(definitions, state?, assumptions)
                .unit_footprint(&ResourceFact::own(part.clone()))
                .map(|unit| unit.required)
        }
        _ => None,
    }
}

/// The same test serves a projected entry unit and a guarded containment
/// selected by a proof. For one guard the peer is itself the other part.
pub(in crate::kernel) fn excluded_by_separation(
    required: &[MemoryRange],
    root: &Resource,
    peer: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> bool {
    if let Some(other) = required_ranges(peer, definitions, state, assumptions)
        && required_overlap(required, &other, assumptions)
    {
        return true;
    }
    // The first guard alone also suffices if its parent is separate from
    // a required range. Probe exact keys without walking its neighbours.
    required.iter().any(|range| {
        crate::instrumentation::record_deterministic_work(1);
        if range.known_constant_span(assumptions).is_none() {
            return false;
        }
        let memory = Resource::Memory(range.clone());
        [(root, &memory), (&memory, root)]
            .into_iter()
            .any(|(left, right)| {
                assumptions.contains_assumed_exact(&Proposition::ResourceSeparate {
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                })
            })
    })
}

fn required_overlap(
    left: &[MemoryRange],
    right: &[MemoryRange],
    assumptions: &PureFactContext,
) -> bool {
    // A single conflicting pair suffices. Avoid the Cartesian product
    // when both selected parts consist of several distinct ranges.
    let (one, others) = match (left, right) {
        ([], _) | (_, []) => return false,
        ([one], others) | (others, [one]) => (one, others),
        _ => {
            let ranges = left.iter().collect::<BTreeSet<_>>();
            return right.iter().any(|range| {
                crate::instrumentation::record_deterministic_work(1);
                ranges.contains(range) && range.known_constant_span(assumptions).is_some()
            });
        }
    };
    others.iter().any(|other| {
        crate::instrumentation::record_deterministic_work(1);
        crate::kernel::primitives::contract_entry_memory_overlap(one, other, assumptions)
    })
}
