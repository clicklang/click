//! Persistent pairing of resource occurrences with trusted pointer classes.
//!
//! Equality only selects candidates. Consumption checks the live occurrence's
//! ownership, quantity and coverage in the ordinary resource algebra. Derived
//! roots are excluded from semantic resource equality and fork with the context.
#[cfg(test)]
mod cell_tests;
#[cfg(test)]
mod owned_overlap_tests;
#[cfg(test)]
mod projection_tests;
mod read_intervals;
mod shape_points;
pub(super) mod structural;
pub(super) mod symbolic;
pub(in crate::kernel) use read_intervals::ReadIntervals;

use super::offset_stem_and_constant;
use super::*;
use crate::kernel::equality_graph::{
    AffineOffset, CallerGraph, CanonicalPointer, ClassCursor, EqualityGraph, PointerClassMerge,
    RangeClasses, RegisteredAddress,
};
use crate::kernel::equality_graph::{undisplaced_by_known_indices, undisplaced_in};
use crate::kernel::{OffsetTree, OffsetView};

/// A selected full-pointer frame can select the same supplier without entering
/// the caller's unconditional graph. The derived input lineage is local to
/// this query, so an index with its checked union cannot serve a weakened
/// context that no longer proves the frame's authority.
fn graph_for_memory_query(assumptions: &PureFactContext, pointer: &Address) -> EqualityGraph {
    let graph = EqualityGraph::clone(&assumptions.equality_graph);
    // A loaded pointer names its read in its block, so an interior access
    // displaces that read by a constant. Check the read itself, with the
    // same complete-cell endpoint evidence, into this query-local graph.
    // Only a pointer the checked walk found stored in the cell is united
    // with the read; another state's read of the same cell is not.
    if matches!(pointer.base, AddressBase::Load(_)) {
        let read = pointer.with_offset(AddressOffset::constant(0));
        if let Some(stored) =
            crate::kernel::memory_history::checked_pointer_read_stored_value(&read, assumptions)
        {
            graph.add_checked_read_equality(&read, &stored);
        }
    }
    // A symbolic read identity can sit as an additive prefix of an interior
    // access. Check only those explicit prefixes, using the same complete-cell
    // endpoint evidence as footprint selection; do not publish equality into
    // the caller.
    let mut offsets = vec![&pointer.offset];
    while let Some(offset) = offsets.pop() {
        if let OffsetView::Add(left, right) = offset.view() {
            offsets.push(right);
            offsets.push(left);
            continue;
        }
        let selected = pointer.with_offset(offset.clone());
        if assumptions
            .retained_pointer_read_application(&selected)
            .is_some()
            && let Some(endpoint) = crate::kernel::memory_history::checked_pointer_read_stored_value(
                &selected,
                assumptions,
            )
        {
            graph.add_checked_read_equality(&selected, &endpoint);
        }
    }
    graph
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum AddressKind {
    OwnedStart,
    ViewedStart,
}

fn range_addresses(range: &MemoryRange, owned: bool) -> Vec<(AddressKind, Address)> {
    let addresses = vec![(
        if owned {
            AddressKind::OwnedStart
        } else {
            AddressKind::ViewedStart
        },
        range.start_pointer(),
    )];
    addresses
}

/// Cold structural ownership queries retain containing intervals even beside
/// nested intervals. One augmented-tree path selects an actual occurrence.
#[derive(Clone, Debug, Default)]
pub(super) struct ConstantOwnershipIntervals(PersistentMap<Address, ReadIntervals>);
impl ConstantOwnershipIntervals {
    pub(super) fn update(
        &mut self,
        origin: &Address,
        start: i128,
        end: i128,
        entry: ResourceEntryId,
        insert: bool,
    ) {
        let mut intervals = self.0.get(origin).cloned().unwrap_or_default();
        let start = AddressCoordinate(AffineOffset::constant(start));
        if insert {
            intervals.insert(start, AddressCoordinate(AffineOffset::constant(end)), entry);
        } else {
            intervals.remove(start, entry);
        }
        self.0 = if intervals.len() == 0 {
            self.0.without_key(origin)
        } else {
            self.0.with_inserted(origin.clone(), intervals)
        };
    }
    pub(super) fn overlap(
        &self,
        origin: &Address,
        start: i128,
        end: i128,
    ) -> Option<ResourceEntryId> {
        self.0.get(origin)?.first_overlap(
            &AddressCoordinate(AffineOffset::constant(start)),
            &AddressCoordinate(AffineOffset::constant(end)),
        )
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct AddressCoordinate(AffineOffset);
impl AddressCoordinate {
    pub(in crate::kernel) fn new(offset: AffineOffset) -> Self {
        Self(offset)
    }
    pub(in crate::kernel) fn offset(&self) -> &AffineOffset {
        &self.0
    }
}
impl Ord for AddressCoordinate {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.address_order(&other.0)
    }
}
impl PartialOrd for AddressCoordinate {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Positive concrete read cores contribute physical byte intervals.
/// Unsupported entries are counted too: an incomplete interval index can
/// supply positive candidates, but cannot establish a decisive miss.
pub(super) fn read_span(fact: &ResourceFact) -> Option<u64> {
    if let ResourceFact::Own(_, quantity) = fact
        && !quantity.as_const().is_some_and(|value| (value as i32) > 0)
    {
        return None;
    }
    let range = fact.memory_range()?;
    // Native constant bounds can supply a physical interval only when both
    // scaled endpoints fit the pointer coordinate domain. Symbolic native
    // bounds remain unsupported; their low words never supply a span.
    if let Some((start, end)) = range.wide_bound_operands() {
        let start = start.uint64_constant()?;
        let end = end.uint64_constant()?;
        let width = u64::from(range.element_width());
        if start >= end || end > i64::MAX as u64 / width {
            return None;
        }
        return end.checked_sub(start)?.checked_mul(width);
    }
    let start = range.constant_start()? as i32;
    let end = range.constant_end()? as i32;
    let count = u64::try_from(i64::from(end) - i64::from(start)).ok()?;
    let width = u64::from(range.element_width());
    let span = count.checked_mul(width)?;
    (span > 0).then_some(span)
}

// A symbolic interval with a constant modular endpoint difference can
// supply a candidate at its exact start. This is only candidate eligibility:
// the ordinary checker still proves signed bounds, width and quantity. Do not
// put such intervals in a complete physical containment summary.
fn start_access_span(fact: &ResourceFact) -> Option<u64> {
    read_span(fact).or_else(|| {
        if let ResourceFact::Own(_, quantity) = fact
            && !quantity.as_const().is_some_and(|value| (value as i32) > 0)
        {
            return None;
        }
        let range = fact.memory_range()?;
        if range.has_wide_bounds() {
            return None;
        }
        let count = crate::kernel::assumptions::affine_bitvector_difference_constant_views(
            range.end_operand(),
            range.start_operand(),
        )?;
        let count = u64::try_from(count).ok()?;
        (count > 0 && count <= i32::MAX as u64)
            .then_some(count.checked_mul(u64::from(range.element_width()))?)
    })
}

// An exact candidate must cover the entire physical access.
fn exact_access_size(fact: &ResourceFact) -> Option<u32> {
    u32::try_from(read_span(fact)?).ok()
}

#[derive(Clone, Debug, Default)]
struct AddressBucket {
    /// Bucket coordinates can differ from the graph representative. Choosing
    /// the larger payload's coordinates lets merges move only the smaller
    /// resource payload, even when the graph chooses the other representative.
    origin: AffineOffset,
    entries: PersistentMap<(AddressKind, AddressCoordinate), ResourceEntryIds>,
    weight: usize,
    read_intervals: ReadIntervals,
    // Writes must not enumerate covering views before reaching an owner.
    // Both summaries follow the same persistent updates and class merges.
    write_intervals: ReadIntervals,
    // A complete partition of owners for bounded boundary checking. The
    // interval tree contains only constant coordinates in this payload's
    // origin; everything else has an explicit occurrence in `boundary_unknown`.
    boundary_origin: AffineOffset,
    boundary_origin_set: bool,
    boundary_intervals: ReadIntervals,
    boundary_entries: ResourceEntryIds,
    boundary_unknown: ResourceEntryIds,
    // All memory owners, independently of views or representable extents.
    // Cardinality selects a sole supplier; quantity and bounds are checked later.
    owners: ResourceEntryIds,
    suppliers: ResourceEntryIds,
    memory_count: usize,
    // Structural queries require constant raw start coordinates.
    general_coordinates: usize,
}

#[derive(Clone, Debug, Default)]
pub(super) struct MemoryAddresses {
    classes: PersistentMap<AddressBase, AddressBucket>,
    // A coordinate overflow must never turn a dropped payload into a miss.
    incomplete: bool,
}

impl MemoryAddresses {
    pub(super) fn update(
        &mut self,
        range: &MemoryRange,
        owned: bool,
        entry: ResourceEntryId,
        insert: bool,
        fact: &ResourceFact,
    ) {
        let span = read_span(fact);
        for (kind, pointer) in range_addresses(range, owned) {
            let Some(offset) = AffineOffset::of(&pointer.offset) else {
                continue;
            };
            self.update_coordinate(pointer.base.clone(), kind, offset, entry, insert, span);
        }
        self.update_memory_count(range.base().base.clone(), entry, owned, insert);
    }

    fn update_in_graph(
        &mut self,
        range: &MemoryRange,
        owned: bool,
        entry: ResourceEntryId,
        insert: bool,
        graph: &EqualityGraph,
        fact: &ResourceFact,
    ) {
        // Track unsupported offsets too: they must prevent a decisive
        // indexed miss, even when they contribute no address row.
        let Some(base) =
            graph.canonical_pointer(&range.base().with_offset(AddressOffset::constant(0)))
        else {
            self.incomplete = true;
            return;
        };
        let span = read_span(fact);
        for (kind, pointer) in range_addresses(range, owned) {
            let Some(pointer) = graph.canonical_pointer(&pointer) else {
                continue;
            };
            self.update_coordinate(
                pointer.representative,
                kind,
                pointer.offset,
                entry,
                insert,
                span,
            );
        }
        self.update_memory_count(base.representative, entry, owned, insert);
    }

    fn update_memory_count(
        &mut self,
        block: AddressBase,
        entry: ResourceEntryId,
        owned: bool,
        insert: bool,
    ) {
        let mut bucket = self.classes.get(&block).cloned().unwrap_or_default();
        if owned {
            bucket.boundary_unknown = if insert && !bucket.boundary_entries.contains(&entry) {
                bucket.boundary_unknown.with_value(entry)
            } else {
                bucket.boundary_unknown.without_value(&entry)
            };
            bucket.owners = if insert {
                bucket.owners.with_value(entry)
            } else {
                bucket.owners.without_value(&entry)
            };
        }
        if owned && !insert && bucket.owners.is_empty() {
            bucket.boundary_origin = AffineOffset::constant(0);
            bucket.boundary_origin_set = false;
        }
        bucket.suppliers = if insert {
            bucket.suppliers.with_value(entry)
        } else {
            bucket.suppliers.without_value(&entry)
        };
        if insert {
            bucket.memory_count += 1;
        } else {
            bucket.memory_count -= 1;
        }
        self.classes = if bucket.weight == 0 && bucket.memory_count == 0 {
            self.classes.without_key(&block)
        } else {
            self.classes.with_inserted(block, bucket)
        };
    }

    fn update_coordinate(
        &mut self,
        block: AddressBase,
        kind: AddressKind,
        offset: AffineOffset,
        entry: ResourceEntryId,
        insert: bool,
        read_span: Option<u64>,
    ) {
        let mut bucket = self.classes.get(&block).cloned().unwrap_or_default();
        let Some(key) = offset.checked_add(&bucket.origin) else {
            self.incomplete = true;
            return;
        };
        let general = !key.is_constant();
        let key = (kind, AddressCoordinate(key));
        let entries = bucket.entries.get(&key).cloned().unwrap_or_default();
        let present = entries.contains(&entry);
        if insert == present {
            return;
        }
        if let Some(span) = read_span {
            for intervals in std::iter::once(&mut bucket.read_intervals)
                .chain((key.0 == AddressKind::OwnedStart).then_some(&mut bucket.write_intervals))
            {
                if insert {
                    if let Some(end) = key
                        .1
                        .0
                        .checked_add(&AffineOffset::constant(i128::from(span)))
                    {
                        intervals.insert(key.1.clone(), AddressCoordinate(end), entry);
                    }
                } else {
                    intervals.remove(key.1.clone(), entry);
                }
            }
        }
        if key.0 == AddressKind::OwnedStart {
            if insert
                && !bucket.boundary_origin_set
                && let Some(origin) = AffineOffset::constant(0).checked_sub(&key.1.0)
            {
                bucket.boundary_origin = origin;
                bucket.boundary_origin_set = true;
            }
            if let Some(start) = key.1.0.checked_add(&bucket.boundary_origin)
                && start.is_constant()
                && let Some(extent) = read_span
            {
                if insert {
                    if let Some(end) =
                        start.checked_add(&AffineOffset::constant(i128::from(extent)))
                        && end.is_constant()
                    {
                        bucket.boundary_intervals.insert(
                            AddressCoordinate(start),
                            AddressCoordinate(end),
                            entry,
                        );
                        bucket.boundary_entries = bucket.boundary_entries.with_value(entry);
                    }
                } else {
                    bucket
                        .boundary_intervals
                        .remove(AddressCoordinate(start), entry);
                    bucket.boundary_entries = bucket.boundary_entries.without_value(&entry);
                }
            }
        }
        if insert {
            bucket.entries = bucket.entries.with_inserted(key, entries.with_value(entry));
            bucket.weight += 1;
            bucket.general_coordinates += usize::from(general);
        } else {
            let entries = entries.without_value(&entry);
            bucket.entries = if entries.is_empty() {
                bucket.entries.without_key(&key)
            } else {
                bucket.entries.with_inserted(key, entries)
            };
            bucket.weight -= 1;
            bucket.general_coordinates -= usize::from(general);
        }
        self.classes = if bucket.weight == 0 && bucket.memory_count == 0 {
            self.classes.without_key(&block)
        } else {
            self.classes.with_inserted(block, bucket)
        };
    }

    fn merge(&mut self, merge: PointerClassMerge) {
        let Some(moved) = self.classes.get(&merge.moved).cloned() else {
            return;
        };
        let kept = self.classes.get(&merge.kept).cloned().unwrap_or_default();
        self.classes = self.classes.without_key(&merge.moved);
        let (mut larger, smaller, shift) = if moved.weight <= kept.weight {
            let Some(shift) = merge
                .moved_from_kept
                .checked_add(&kept.origin)
                .and_then(|value| value.checked_sub(&moved.origin))
            else {
                self.incomplete = true;
                return;
            };
            (kept, moved, shift)
        } else {
            let Some(origin) = moved.origin.checked_sub(&merge.moved_from_kept) else {
                self.incomplete = true;
                return;
            };
            let Some(shift) = origin.checked_sub(&kept.origin) else {
                self.incomplete = true;
                return;
            };
            let mut moved = moved;
            moved.origin = origin;
            (moved, kept, shift)
        };
        if !larger.boundary_origin_set
            && smaller.boundary_origin_set
            && let Some(origin) = smaller.boundary_origin.checked_sub(&shift)
        {
            larger.boundary_origin = origin;
            larger.boundary_origin_set = true;
        }
        let boundary_shift = shift
            .checked_add(&larger.boundary_origin)
            .and_then(|offset| offset.checked_sub(&smaller.boundary_origin));
        larger.memory_count += smaller.memory_count;
        for entry in smaller.suppliers.iter() {
            crate::instrumentation::record_deterministic_work(1);
            larger.suppliers = larger.suppliers.with_value(*entry);
        }
        for entry in smaller.owners.iter() {
            crate::instrumentation::record_deterministic_work(1);
            larger.owners = larger.owners.with_value(*entry);
            larger.boundary_unknown = larger.boundary_unknown.with_value(*entry);
        }
        for (start, end, entry) in smaller.boundary_intervals.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(boundary_shift) = &boundary_shift
                && let Some((start, end)) = start
                    .0
                    .checked_add(boundary_shift)
                    .zip(end.0.checked_add(boundary_shift))
                && start.is_constant()
                && end.is_constant()
            {
                larger.boundary_intervals.insert(
                    AddressCoordinate(start),
                    AddressCoordinate(end),
                    entry,
                );
                larger.boundary_entries = larger.boundary_entries.with_value(entry);
                larger.boundary_unknown = larger.boundary_unknown.without_value(&entry);
            }
        }
        for (larger_intervals, smaller_intervals) in [
            (&mut larger.read_intervals, &smaller.read_intervals),
            (&mut larger.write_intervals, &smaller.write_intervals),
        ] {
            for (start, end, entry) in smaller_intervals.iter() {
                let Some(start) = start.0.checked_add(&shift) else {
                    self.incomplete = true;
                    continue;
                };
                let Some(end) = end.0.checked_add(&shift) else {
                    self.incomplete = true;
                    continue;
                };
                larger_intervals.insert(AddressCoordinate(start), AddressCoordinate(end), entry);
            }
        }
        for ((kind, offset), entries) in smaller.entries.iter() {
            crate::instrumentation::record_deterministic_work(1);
            let Some(offset) = offset.0.checked_add(&shift) else {
                self.incomplete = true;
                continue;
            };
            let general = !offset.is_constant();
            let offset = (kind.clone(), AddressCoordinate(offset));
            let mut combined = larger.entries.get(&offset).cloned().unwrap_or_default();
            for entry in entries.iter() {
                crate::instrumentation::record_deterministic_work(1);
                if !combined.contains(entry) {
                    combined = combined.with_value(*entry);
                    larger.weight += 1;
                    larger.general_coordinates += usize::from(general);
                }
            }
            larger.entries = larger.entries.with_inserted(offset, combined);
        }
        self.classes = self.classes.with_inserted(merge.kept, larger);
    }
}

/// The keys are immutable resource revisions. A graph can have several
/// frames in flight (for example a caller and a contract). Neither a
/// resource clone nor a lookup can transplant another graph's class IDs.
#[derive(Clone, Default)]
pub(in crate::kernel) struct MemoryFrames(
    PersistentMap<usize, std::sync::Arc<RegisteredFrame>>,
    EarliestRevisions,
);

/// The depth of the earliest registered revision of each input, by input. A
/// lookup of a later revision looks back no further, and one of an input
/// the graph never registered does not look back at all.
type EarliestRevisions = PersistentMap<usize, (std::sync::Weak<()>, usize)>;

struct RegisteredFrame {
    // Keep the revision's address reserved without retaining its history.
    _revision: std::sync::Weak<ResourceContextChange>,
    cursor: ClassCursor,
    addresses: MemoryAddresses,
    points: AddressPoints,
    shapes: shape_points::ShapePoints,
    symbolic: symbolic::RangeSupports,
}

impl MemoryFrames {
    fn get(
        graph: &EqualityGraph,
        storage: &ResourceContextStorage,
    ) -> Option<std::sync::Arc<RegisteredFrame>> {
        Self::at(graph, storage.history.as_ref()?)
    }

    fn at(
        graph: &EqualityGraph,
        revision: &std::sync::Arc<ResourceContextChange>,
    ) -> Option<std::sync::Arc<RegisteredFrame>> {
        let key = std::sync::Arc::as_ptr(revision) as usize;
        graph.with_memory_frames(|frames| frames.0.get(&key).cloned())
    }

    fn publish(graph: &EqualityGraph, index: &PairedMemoryIndex) {
        let Some(revision) = index.resources.history.as_ref() else {
            return;
        };
        let frame = RegisteredFrame {
            _revision: std::sync::Arc::downgrade(revision),
            cursor: index.graph.class_cursor(),
            addresses: index.addresses.clone(),
            points: index.points.clone(),
            shapes: index.shapes.clone(),
            symbolic: index.symbolic.clone(),
        };
        graph.with_memory_frames(|frames| {
            frames.0.insert(
                std::sync::Arc::as_ptr(revision) as usize,
                std::sync::Arc::new(frame),
            );
            let origin = &index.resources.origin;
            let input = std::sync::Arc::as_ptr(origin) as usize;
            if frames
                .1
                .get(&input)
                .is_none_or(|(_, depth)| revision.depth < *depth)
            {
                let origin = std::sync::Arc::downgrade(origin);
                frames.1.insert(input, (origin, revision.depth));
            }
        });
    }

    /// The depth of the earliest registered revision of this input.
    fn earliest(graph: &EqualityGraph, storage: &ResourceContextStorage) -> Option<usize> {
        let input = std::sync::Arc::as_ptr(&storage.origin) as usize;
        graph.with_memory_frames(|frames| frames.1.get(&input).map(|(_, depth)| *depth))
    }
}

#[derive(Clone)]
pub(super) struct PairedMemoryIndex {
    resources: std::sync::Arc<ResourceContextStorage>,
    query: PreparedQuery,
    // Read-only witness for retained call frames and selected candidates.
    // Class deltas and source IDs come from the live graph's registry.
    graph: EqualityGraph,
    addresses: MemoryAddresses,
    points: AddressPoints,
    shapes: shape_points::ShapePoints,
    symbolic: symbolic::RangeSupports,
    points_initialized: bool,
}

impl PairedMemoryIndex {
    /// Published intervals use the graph's representative. A raw frame
    /// keeps written block coordinates. Select one such block directly,
    /// without enumerating class members or replaying their merges.
    fn interval_point(&self, pointer: &Address) -> Option<CanonicalPointer> {
        let point = self.graph.canonical_pointer(pointer)?;
        if self.points_initialized {
            return Some(point);
        }
        let classes = &self.addresses.classes;
        let block = if classes.contains_key(&pointer.base) {
            &pointer.base
        } else if classes.contains_key(&point.representative) {
            return Some(point);
        } else if classes.len() == 1 {
            classes.iter().next()?.0
        } else {
            &self.graph.sole_affine_member(&point.representative)?
        };
        if *block == point.representative {
            return Some(point);
        }
        let selected = self.graph.pointer_in_block(pointer, block)?;
        Some(CanonicalPointer {
            representative: selected.base.clone(),
            offset: AffineOffset::of(&selected.offset)?,
        })
    }
}

/// A live producer can add resource deltas to the graph that admitted it.
/// A retained snapshot may nominate a call-frame spelling. The caller
/// always checks it before use and never imports the snapshot's class IDs.
#[derive(Default)]
pub(super) struct MemoryPairings {
    published: Option<std::sync::Arc<PairedMemoryIndex>>,
    caller: std::sync::Weak<EqualityGraph>,
}

impl Clone for MemoryPairings {
    fn clone(&self) -> Self {
        // A resource fork has no permission to write into its parent's graph.
        Self {
            published: self.published.clone(),
            caller: Default::default(),
        }
    }
}

/// A payload attached to typed address classes in the trusted graph. It has
/// no equality solver of its own: graph merges move only affected entries.
#[derive(Clone, Default)]
struct AddressPointBucket {
    // Fold selection considers every occurrence. Reads select only entries
    // with the requested checked footprint, independent of other shapes at
    // this address or elsewhere in the address-base class.
    entries: ResourceEntryIds,
    // Symbolic fragment selection must not enumerate views to find an owner.
    owners: ResourceEntryIds,
    reads: PersistentMap<u32, ResourceEntryIds>,
    // Writes require their own payload: a read footprint may contain only
    // views, even when a larger owner shares the same start address.
    writes: PersistentMap<u32, ResourceEntryIds>,
    read_capacities: PersistentMap<u64, ResourceEntryIds>,
    write_capacities: PersistentMap<u64, ResourceEntryIds>,
}

#[derive(Clone, Default)]
struct AddressPoints {
    classes: PersistentMap<u64, AddressPointBucket>,
    entries: PersistentMap<ResourceEntryId, u64>,
}

/// A single resource delta (or a cold build) has two phases. Register
/// every changed input, then use the final roots in that same graph.
/// These registrations are local to this update.
struct EntryUpdate<'a> {
    entry: ResourceEntryId,
    insert: bool,
    fact: &'a ResourceFact,
    registered: Option<Registration>,
}

enum Registration {
    Memory(
        RangeClasses,
        symbolic::EdgeClasses,
        Option<symbolic::UndisplacedClass>,
    ),
    Shape(shape_points::RegisteredShape),
}

impl<'a> EntryUpdate<'a> {
    fn new(entry: ResourceEntryId, insert: bool, fact: &'a ResourceFact) -> Self {
        Self {
            entry,
            insert,
            fact,
            registered: None,
        }
    }

    fn register(&mut self, graph: &EqualityGraph, symbolic: &mut symbolic::RangeSupports) {
        self.registered = if let Some(range) = self.fact.memory_range() {
            // `p[k..k]` supplies nothing, and is itself owed to nobody: filed at
            // its address, it would hide the piece that starts there.
            if !range.has_wide_bounds()
                && crate::kernel::machine_operand_syntax_cmp(
                    range.start_operand(),
                    range.end_operand(),
                )
                .is_eq()
            {
                return;
            }
            let classes = symbolic.register(range, graph);
            // A removal finds the edges it was filed under.
            let edges = if self.insert && self.fact.is_own() {
                symbolic::EdgeClasses::register(range, graph)
            } else {
                Default::default()
            };
            let undisplaced = self
                .insert
                .then(|| symbolic::UndisplacedClass::register(range, graph))
                .flatten();
            Some(Registration::Memory(classes, edges, undisplaced))
        } else {
            shape_points::ShapePoints::register(self.fact, graph).map(Registration::Shape)
        };
    }

    fn apply(
        self,
        graph: &EqualityGraph,
        points: &mut AddressPoints,
        shapes: &mut shape_points::ShapePoints,
        symbolic: &mut symbolic::RangeSupports,
    ) {
        let Self {
            entry,
            insert,
            fact,
            registered,
        } = self;
        match registered {
            Some(Registration::Memory(classes, edges, undisplaced)) => {
                symbolic.update_edges(entry, insert, edges, graph);
                points.update(entry, insert, fact, graph, &classes);
                symbolic.update(entry, insert, fact, graph, classes, undisplaced);
            }
            Some(Registration::Shape(shape)) => shapes.update(entry, insert, shape, graph),
            None => {}
        }
    }
}

impl AddressPoints {
    fn merge(&mut self, moved: u64, kept: u64) {
        let Some(mut smaller) = self.classes.get(&moved).cloned() else {
            return;
        };
        let mut larger = self.classes.get(&kept).cloned().unwrap_or_default();
        self.classes.remove(&moved);
        if larger.entries.len() < smaller.entries.len() {
            std::mem::swap(&mut larger, &mut smaller);
        }
        for entry in smaller.entries.iter() {
            crate::instrumentation::record_deterministic_work(1);
            larger.entries = larger.entries.with_value(*entry);
        }
        for entry in smaller.owners.iter() {
            crate::instrumentation::record_deterministic_work(1);
            larger.owners = larger.owners.with_value(*entry);
        }
        // Each occurrence contributes at most two footprints per access kind. Using the
        // same smaller occurrence payload for both indexes bounds all moves,
        // even when the graph chooses the other class representative.
        for (larger_access, smaller_access) in [
            (&mut larger.reads, &smaller.reads),
            (&mut larger.writes, &smaller.writes),
        ] {
            for (bytes, entries) in smaller_access.iter() {
                let mut combined = larger_access.get(bytes).cloned().unwrap_or_default();
                for entry in entries.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    combined = combined.with_value(*entry);
                }
                larger_access.insert(*bytes, combined);
            }
        }
        for (larger_access, smaller_access) in [
            (&mut larger.read_capacities, &smaller.read_capacities),
            (&mut larger.write_capacities, &smaller.write_capacities),
        ] {
            for (bytes, entries) in smaller_access.iter() {
                let mut combined = larger_access.get(bytes).cloned().unwrap_or_default();
                for entry in entries.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    combined = combined.with_value(*entry);
                }
                larger_access.insert(*bytes, combined);
            }
        }
        self.classes.insert(kept, larger);
    }
    fn update(
        &mut self,
        entry: ResourceEntryId,
        insert: bool,
        fact: &ResourceFact,
        graph: &EqualityGraph,
        classes: &RangeClasses,
    ) {
        let class = if insert {
            let class = graph.address_class(classes.start);
            self.entries.insert(entry, class);
            class
        } else {
            let Some(class) = self.entries.get(&entry).copied() else {
                return;
            };
            self.entries.remove(&entry);
            graph.address_class_root(class)
        };
        let mut bucket = self.classes.get(&class).cloned().unwrap_or_default();
        bucket.entries = if insert {
            bucket.entries.with_value(entry)
        } else {
            bucket.entries.without_value(&entry)
        };
        if fact.is_own() {
            bucket.owners = if insert {
                bucket.owners.with_value(entry)
            } else {
                bucket.owners.without_value(&entry)
            };
        }
        if let Some(span) = start_access_span(fact) {
            for access in std::iter::once(&mut bucket.read_capacities)
                .chain(fact.is_own().then_some(&mut bucket.write_capacities))
            {
                let entries = access.get(&span).cloned().unwrap_or_default();
                let entries = if insert {
                    entries.with_value(entry)
                } else {
                    entries.without_value(&entry)
                };
                if entries.is_empty() {
                    access.remove(&span);
                } else {
                    access.insert(span, entries);
                }
            }
        }
        if let Some(bytes) = exact_access_size(fact) {
            for access in std::iter::once(&mut bucket.reads)
                .chain(fact.is_own().then_some(&mut bucket.writes))
            {
                let entries = access.get(&bytes).cloned().unwrap_or_default();
                let entries = if insert {
                    entries.with_value(entry)
                } else {
                    entries.without_value(&entry)
                };
                if entries.is_empty() {
                    access.remove(&bytes);
                } else {
                    access.insert(bytes, entries);
                }
            }
        }
        if bucket.entries.is_empty() {
            self.classes.remove(&class);
        } else {
            self.classes.insert(class, bucket);
        }
    }
}

pub(super) enum MemoryAccessEntries {
    Intervals(read_intervals::CoveringIntervals),
    Relative(Box<dyn Iterator<Item = ResourceEntryId>>),
    /// Found where the facts give each index of the access a value.
    AtKnownPlace(Option<ResourceEntryId>),
    Prefixed(Option<ResourceEntryId>, read_intervals::CoveringIntervals),
    Exact(crate::persistent::OwnedSetValues<ResourceEntryId>),
    SingleSupplier(Option<ResourceEntryId>),
    Structural(std::collections::btree_set::IntoIter<ResourceEntryId>),
}
impl Iterator for MemoryAccessEntries {
    type Item = ResourceEntryId;
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Intervals(entries) => entries.next(),
            Self::Relative(entries) => entries.next(),
            Self::Prefixed(first, entries) => first.take().or_else(|| entries.next()),
            Self::Exact(entries) => entries.next(),
            Self::SingleSupplier(entry) | Self::AtKnownPlace(entry) => entry.take(),
            Self::Structural(entries) => entries.next(),
        }
    }
}
impl MemoryAccessEntries {
    pub(super) fn exact(&self) -> bool {
        matches!(self, Self::Exact(_))
    }
}

/// Candidates and their address evidence retain the same private graph
/// checkpoint. Class IDs and representative coordinates never cross forks.
pub(super) struct MemoryAccessCandidates {
    entries: MemoryAccessEntries,
    query: Address,
    index: std::sync::Arc<PairedMemoryIndex>,
    preferred_owner: Option<(ResourceEntryId, bool)>,
}
impl Iterator for MemoryAccessCandidates {
    type Item = ResourceEntryId;
    fn next(&mut self) -> Option<Self::Item> {
        let Some((owner, pending)) = &mut self.preferred_owner else {
            return self.entries.next();
        };
        if std::mem::take(pending) {
            return Some(*owner);
        }
        let owner = *owner;
        self.entries.find(|entry| *entry != owner)
    }
}
/// One implicit supplier selected by the address/width index. A failed quantity,
/// provenance, or containment check is final; checking cannot request alternatives.
/// Explicit footprint composition keeps its separate, output-sensitive iterator.
pub(super) struct SelectedMemoryAccess {
    source: MemoryAccessCandidates,
    bounded_alias: Option<Address>,
    entry: ResourceEntryId,
}
impl SelectedMemoryAccess {
    pub(super) fn entry(&self) -> ResourceEntryId {
        self.entry
    }
    pub(super) fn address(&self) -> Option<Address> {
        self.bounded_alias
            .clone()
            .or_else(|| self.source.address(self.entry))
    }
}
impl MemoryAccessCandidates {
    fn select(mut self) -> Option<SelectedMemoryAccess> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select indexed memory supplier", 1);
        let entry = self.next()?;
        Some(SelectedMemoryAccess {
            source: self,
            bounded_alias: None,
            entry,
        })
    }

    // Affine interval hits are tentative. A view of a split prefix must not
    // hide the sole owner of the query's selected base. Keep the supplier in
    // this same graph checkpoint and let the ordinary consumer check it.
    fn prefer_owned_supplier(mut self, read: bool, bytes: u32) -> Self {
        if read && !self.entries.exact() {
            let direct =
                self.index
                    .query
                    .sole_access_supplier(&self.index.symbolic, &self.query, true);
            let owner = direct.or_else(|| {
                self.index.query.additive.as_ref().and_then(|query| {
                    self.index
                        .query
                        .sole_access_supplier(&self.index.symbolic, query, true)
                })
            });
            // Structural supplier indexes also retain zero quantities and
            // other fields of the same object. Such an owner must not hide the
            // interval selected for this access. Read only this occurrence's
            // indexed coordinates; unknown symbolic coverage remains tentative.
            self.preferred_owner = owner
                .filter(|entry| {
                    let Some(fact) = self.index.resources.facts.get(entry) else {
                        return false;
                    };
                    if fact.owned_quantity() == Some(0) {
                        return false;
                    }
                    let in_span = || {
                        let range = fact.memory_range()?;
                        let start = i128::from(range.signed_constant_start()?)
                            * i128::from(range.element_width());
                        let end = i128::from(range.signed_constant_end()?)
                            * i128::from(range.element_width());
                        let graph = &self.index.graph;
                        let affine = || {
                            let query = graph.canonical_pointer(&self.query)?;
                            let base = graph.canonical_pointer(range.base())?;
                            (query.representative == base.representative)
                                .then(|| query.offset.constant_difference(&base.offset))?
                        };
                        // Equal pointers need not share an affine class.
                        let offset = affine().or_else(|| {
                            let (query, from) = undisplaced_in(graph, &self.query);
                            let (base, to) = undisplaced_in(graph, range.base());
                            let class = |root| graph.address_class(graph.register_address(root));
                            (class(&query) == class(&base)).then(|| from - to)
                        })?;
                        let bytes = i128::from(bytes);
                        Some(start <= offset && offset.checked_add(bytes)? <= end)
                    };
                    in_span() != Some(false)
                })
                .map(|entry| (entry, true));
        }
        self
    }

    #[cfg(test)]
    fn exact(&self) -> bool {
        self.entries.exact()
    }

    /// Align the retained occurrence against this query and this graph fork.
    /// Consumers supply an occurrence ID, never an alternate pointer spelling
    /// or a reconstructed range. Equality supplies evidence, not permission;
    /// the ordinary checker still validates quantity, width and containment.
    pub(super) fn address(&self, entry: ResourceEntryId) -> Option<Address> {
        let range = self.index.resources.facts.get(&entry)?.memory_range()?;
        if self.entries.exact() {
            let start = range.start_pointer();
            self.index
                .graph
                .are_equal(&self.query, &start)
                .then_some(start)
        } else {
            if range.has_wide_bounds() {
                // A narrow alias can share this address while carrying none
                // of the bounds stated on its native producer's index.
                // Preserve that index as borrow matching already does; the
                // caller still checks width, quantity, and containment.
                return self
                    .index
                    .graph
                    .pointer_at_base_with_wide_index(&self.query, range.base());
            }
            if let Some(address) = self
                .index
                .graph
                .pointer_at_constant_base(&self.query, range.base())
            {
                return Some(address);
            }
            let spelling = if matches!(self.query.offset.view(), OffsetView::Add(_, _)) {
                self.query.clone()
            } else {
                self.index
                    .graph
                    .additive_address(&self.query)
                    .unwrap_or_else(|| self.query.clone())
            };
            let aligned = self.index.graph.pointer_at_base(&spelling, range.base());
            // A sum of several indices is no index into the range. One alone
            // stays: what a call takes at `p + i` it gives back under that name.
            let one_index = |aligned: &Address| {
                aligned
                    .offset_from_base(range.base())
                    .is_some_and(|offset| {
                        let (index, _) = offset_stem_and_constant(&offset);
                        !index.is_some_and(|index| matches!(index.view(), OffsetView::Add(..)))
                    })
            };
            if matches!(self.entries, MemoryAccessEntries::AtKnownPlace(_))
                && !aligned.as_ref().is_some_and(one_index)
            {
                return self.at_known_place(range.base());
            }
            aligned
        }
    }

    /// The query a constant distance after `base`, where the facts give each
    /// index between the two a value.
    fn at_known_place(&self, base: &Address) -> Option<Address> {
        let graph = &self.index.graph;
        let [(query, from), (root, to)] =
            [&self.query, base].map(|place| undisplaced_by_known_indices(graph, place));
        let class = |place: &Address| graph.address_class(graph.register_address(place));
        let bytes = i64::try_from(from.checked_sub(to)?).ok()?;
        (class(&query) == class(&root)).then(|| {
            base.with_offset(AddressOffset::add(
                base.offset.clone(),
                AddressOffset::constant(bytes),
            ))
        })
    }
}

/// Pure composition provenance is a derived source index, not a resource
/// context that callers may consume. It retains its first source's persistent
/// storage and adds only explicitly admitted source deltas thereafter.
#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct ObjectEvidenceSources {
    resources: ResourceContext,
    partition_sources: PersistentMap<Address, imbl::Vector<ResourceContext>>,
    source_checkpoints: PersistentMap<usize, ResourceContext>,
    // Address selection retains only producer-published inputs. Raw provenance
    // sources remain cheap to hold and never initialize a logical read index.
    address_resources: ResourceContext,
    address_source_checkpoints: PersistentMap<usize, ResourceContext>,
}
impl ObjectEvidenceSources {
    pub(in crate::kernel) fn admit(
        &mut self,
        changes: &mut super::resource_algebra::AdmissionChanges<'_>,
        graph: &CallerGraph,
    ) {
        let source = changes.source;
        if !source.borrow_dependencies.map.is_empty() {
            let origin = std::sync::Arc::as_ptr(&source.storage.origin) as usize;
            let delta = self
                .source_checkpoints
                .get(&origin)
                .and_then(|prior| changes.memory_since(prior));
            let facts = delta.unwrap_or_else(|| source.iter().cloned().collect());
            let mut bases = facts
                .iter()
                .inspect(|_| crate::instrumentation::record_deterministic_work(1))
                .filter_map(|fact| fact.memory_range())
                .map(|range| range.base().clone())
                .collect::<std::collections::BTreeSet<_>>();
            if let Some(prior) = self.source_checkpoints.get(&origin) {
                for occurrence in source
                    .borrow_dependencies
                    .changed_occurrences_since(&prior.borrow_dependencies)
                {
                    if let Some(binding) = source.borrow_dependency(occurrence)
                        && let Some(range) = binding.viewed.memory_range()
                    {
                        bases.insert(range.base().clone());
                    }
                }
            }
            for base in bases {
                crate::instrumentation::record_deterministic_work(1);
                let mut sources = self
                    .partition_sources
                    .get(&base)
                    .cloned()
                    .unwrap_or_default();
                sources.push_back(source.clone());
                self.partition_sources.insert(base, sources);
            }
        }
        Self::admit_into(
            &mut self.resources,
            &mut self.source_checkpoints,
            changes,
            true,
        );
        if !source.storage.index.memory_by_block.is_empty()
            && source
                .memory_equalities
                .lock()
                .expect("memory equality index")
                .published
                .is_some()
        {
            self.register_admitted_addresses(changes, graph);
        }
    }

    /// Only sources that changed a queried address are candidates. Persistent
    /// delta admission avoids rescanning unchanged resources or proof history.
    pub(in crate::kernel) fn partition_sources_at<'a>(
        &'a self,
        pointers: &[&Address],
    ) -> impl Iterator<Item = &'a ResourceContext> {
        let mut keys = std::collections::BTreeSet::new();
        for pointer in pointers {
            let mut base = (*pointer).clone();
            loop {
                keys.insert(base.clone());
                let next = match base.offset.view() {
                    OffsetView::Add(left, _) => left.clone(),
                    OffsetView::Constant(value) if value != 0 => AddressOffset::constant(0),
                    _ => break,
                };
                base.set_offset(next);
            }
        }
        keys.into_iter().flat_map(move |key| {
            crate::instrumentation::record_deterministic_work(1);
            self.partition_sources
                .get(&key)
                .into_iter()
                .flat_map(|sources| sources.iter().rev())
                .inspect(|_| crate::instrumentation::record_deterministic_work(1))
        })
    }

    fn admit_into(
        resources: &mut ResourceContext,
        checkpoints: &mut PersistentMap<usize, ResourceContext>,
        changes: &mut super::resource_algebra::AdmissionChanges<'_>,
        inherit_first: bool,
    ) {
        let source = changes.source;
        // Retained sources keep their origin alive; keys cannot be reused.
        let origin = std::sync::Arc::as_ptr(&source.storage.origin) as usize;
        let delta = checkpoints
            .get(&origin)
            .and_then(|prior| changes.memory_since(prior));
        if resources.is_empty() && inherit_first {
            *resources = source.clone();
        } else if let Some(delta) = delta {
            *resources = resources.clone().unchecked_with_facts(delta);
        } else {
            // Raw and observable forms can share memory inputs without
            // sharing an admission history. Compare their persistent input
            // indexes, admitting only facts absent from the accumulated set.
            let held = resources.memory_input_facts();
            let incoming = source.memory_input_facts();
            let added = if incoming.len() < held.len() {
                // A small contract beside a large caller frame: removed
                // caller facts are irrelevant to monotone admission.
                incoming
                    .keys()
                    .filter(|fact| !held.contains_key(*fact))
                    .cloned()
                    .collect::<Vec<_>>()
            } else {
                held.diff(incoming)
                    .filter_map(|change| match change {
                        HashedOrdMapChange::Added(fact) => Some(fact.clone()),
                        HashedOrdMapChange::Changed(_) | HashedOrdMapChange::Removed(_) => None,
                    })
                    .collect::<Vec<_>>()
            };
            *resources = resources.clone().unchecked_with_facts(added);
        }
        checkpoints.insert(origin, source.clone());
    }

    /// Inherit the first input when this graph already has its frame. For
    /// a composition supplied by a sibling, insert the newly stated memory
    /// facts into the receiving graph's address projection. This uses the
    /// same set difference as every later composition, never the sibling's
    /// class IDs, non-memory resources or mutation history.
    fn register_admitted_addresses(
        &mut self,
        changes: &mut super::resource_algebra::AdmissionChanges<'_>,
        graph: &CallerGraph,
    ) {
        let previous = self.address_resources.storage.clone();
        let inherit_first =
            self.address_resources.is_empty() && changes.source.memory_frame(graph).is_some();
        Self::admit_into(
            &mut self.address_resources,
            &mut self.address_source_checkpoints,
            changes,
            inherit_first,
        );
        let index = self
            .address_resources
            .updated_memory_index(&previous, graph)
            .expect("admitted addresses must extend the receiving graph's own frame");
        self.address_resources.retain_memory_index(graph, index);
    }

    /// Apply admitted class deltas at their producer, so selecting a logical
    /// address never catches up by walking unrelated equality history.
    pub(in crate::kernel) fn advance_memory_equalities(&self, assumptions: &PureFactContext) {
        self.address_resources
            .advance_prepared_memory_equalities(assumptions);
    }

    /// Select one admitted footprint's address coordinates through the class
    /// index. Its quantity and span grant no authority to a logical read.
    pub(in crate::kernel) fn memory_address_spelling(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> Option<Address> {
        // A logical read cannot publish an ambient input or initialize its
        // suppliers. Construction and checked proof boundaries do that work.
        self.address_resources
            .memory_equalities
            .lock()
            .expect("memory equality index")
            .published
            .as_ref()?;
        let candidates = self
            .address_resources
            .read_access(pointer, 1, assumptions)?;
        let entry = candidates.entry();
        let range = candidates
            .source
            .index
            .resources
            .facts
            .get(&entry)?
            .memory_range()?;
        // A loaded pointer can have a variable offset within its storage
        // block. Preserve the supplier's complete base, rather than asking
        // for a constant displacement from that block's zero coordinate.
        candidates
            .source
            .index
            .graph
            .pointer_at_constant_base(pointer, range.base())
    }

    pub(in crate::kernel) fn memory_object_evidence(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> Option<&ResourceFact> {
        self.resources.memory_object_evidence(pointer, assumptions)
    }
}

/// Explicit supplier occurrences and the graph checkpoint which selected them.
/// Consumers cannot replace this evidence with a spelling from another fork.
pub(super) struct MemoryFactCandidates {
    pub(super) entries: MemoryFactEntries,
    index: std::sync::Arc<PairedMemoryIndex>,
}
/// One explicit bound in object-relative element coordinates. This is a
/// candidate key, not a numeric equality or a provenance judgment: combining
/// bitvector indices can wrap, and ordinary coverage/merging must validate the
/// selected original footprints. No alternative resource spelling is tried.
fn memory_candidate_coordinate(
    range: &MemoryRange,
    bound: MachineOperandView<'_>,
) -> Option<(Address, SharedMachineIntegerTerm)> {
    let base = range.base().object_base();
    let delta = range
        .base()
        .exact_element_delta_from_base(&base, range.element_width(), None)?;
    let constant = i32::try_from(delta.constant).ok()? as u32;
    Some((
        base,
        crate::kernel::assumptions::index_binary(
            MachineBinaryOp::Add,
            crate::kernel::assumptions::index_binary(
                MachineBinaryOp::Add,
                delta.index.operand_view(),
                bound,
            )
            .operand_view(),
            MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(constant)),
        ),
    ))
}

/// Supplier delivery is lazy: a direct proof pays only for the occurrences it
/// checks. Only explicit fragment composition exhausts the selected frontier.
pub(super) struct MemoryFactEntries {
    index: std::sync::Arc<PairedMemoryIndex>,
    range: MemoryRange,
    owned: bool,
    assumptions: PureFactContext,
    bound_coordinates: Option<(Address, SharedMachineIntegerTerm)>,
}
impl MemoryFactEntries {
    /// Nominate one whole-range supplier using an indexed footprint, covering
    /// interval, or a unique start witness. Fragment chains and ambiguous
    /// premise buckets are left to composition/search. The consumer checks
    /// the nominated entry once.
    pub(super) fn single_supplier(&self) -> Option<ResourceEntryId> {
        crate::instrumentation::record_deterministic_work(1);
        let index = &self.index;
        let range = &self.range;
        let exact = if self.owned {
            ResourceFact::own_memory(range.clone())
        } else {
            ResourceFact::view_memory(range.clone())
        };
        if let Some(entries) = index.resources.index.exact.get(&exact) {
            return entries.iter().next().copied();
        }
        if let Some(entries) = index
            .resources
            .index
            .by_resource
            .get(&Resource::Memory(range.clone()))
            && entries.len() == 1
        {
            let entry = *entries.iter().next()?;
            if !self.owned || index.resources.facts.get(&entry)?.is_own() {
                return Some(entry);
            }
        }
        if index.points_initialized {
            if let Some(class) = index.query.footprint
                && let Some(entries) = index.symbolic.footprint_entries(class, self.owned)
                && entries.len() == 1
            {
                return entries.iter().next().copied();
            }
            // An exact start address with one supplier is more precise than
            // a tentative affine covering interval. In particular x[j..j+1]
            // must supply x+j before an unrelated symbolic prefix is tried.
            if let Some(class) = index.query.class(&range.start_pointer())
                && let Some(bucket) = index.points.classes.get(&class)
            {
                let entries = if self.owned {
                    &bucket.owners
                } else {
                    &bucket.entries
                };
                if entries.len() == 1 {
                    return entries.iter().next().copied();
                }
            }
            if let Some(mut entries) =
                index
                    .symbolic
                    .relative_entries(range, self.owned, &index.query, &index.graph)
                && let Some(entry) = entries.next()
            {
                return Some(entry);
            }
            if let Some(entry) = self.sole_joined_start_supplier() {
                return Some(entry);
            }
        }
        let start_pointer = range.start_pointer();
        let end_pointer = range.end_pointer();
        if let (Some(point), Some(limit)) = (
            index.interval_point(&start_pointer),
            index.interval_point(&end_pointer),
        ) && point.representative == limit.representative
            && limit
                .offset
                .constant_difference(&point.offset)
                .is_some_and(|bytes| bytes > 0)
            && let Some(bucket) = index.addresses.classes.get(&point.representative)
            && let (Some(start), Some(end)) = (
                point.offset.checked_add(&bucket.origin),
                limit.offset.checked_add(&bucket.origin),
            )
        {
            let intervals = if self.owned {
                &bucket.write_intervals
            } else {
                &bucket.read_intervals
            };
            if let Some(entry) = intervals
                .covering(&AddressCoordinate(start), &AddressCoordinate(end))
                .next()
            {
                return Some(entry);
            }
        }
        if !index.points_initialized {
            return None;
        }
        ResourceContext::entries_at_bounded_place(
            index,
            &start_pointer,
            &end_pointer,
            self.owned,
            &self.assumptions,
        )
        .and_then(|mut entries| entries.next())
        .or_else(|| self.sole_ordered_start_supplier())
        .or_else(|| self.one_sided_owner())
        .or_else(|| self.owner_by_edge())
        .or_else(|| {
            index
                .query
                .sole_access_supplier(&index.symbolic, &start_pointer, self.owned)
                .or_else(|| {
                    ResourceContext::sole_affine_supplier(index, &start_pointer, self.owned)
                })
        })
    }

    /// The one supplier that starts where `(x + i)[s..e]` does, spelled as one
    /// index, `x[i + s]`: how the rest of `x` after `(x + i)[0..s]` is.
    fn sole_joined_start_supplier(&self) -> Option<ResourceEntryId> {
        let start = joined_start(&self.range)?;
        let address = self.index.graph.register_address(&start);
        let class = self.index.graph.address_class(address);
        let bucket = self.index.points.classes.get(&class)?;
        let entries = if self.owned {
            &bucket.owners
        } else {
            &bucket.entries
        };
        (entries.len() == 1).then(|| *entries.iter().next().expect("one supplier"))
    }

    /// The owned piece beside a window taken at a symbolic index.
    fn owner_by_edge(&self) -> Option<ResourceEntryId> {
        let index = &self.index;
        index
            .symbolic
            .owner_by_edge(&self.range, &index.graph, &index.resources.facts)
    }

    /// The owned piece that holds a constant range up to a symbolic edge.
    fn one_sided_owner(&self) -> Option<ResourceEntryId> {
        let elements = i128::from(self.range.signed_constant_end()?)
            .checked_sub(i128::from(self.range.signed_constant_start()?))
            .filter(|elements| *elements > 0)?;
        let index = &self.index;
        index.symbolic.one_sided_owner(
            &self.range.start_pointer(),
            elements * i128::from(self.range.element_width()),
            &index.graph,
            &index.resources.facts,
            &self.assumptions,
        )
    }

    fn sole_ordered_start_supplier(&self) -> Option<ResourceEntryId> {
        use crate::kernel::machine_integer::Relation;

        let (base, start) = self.bound_coordinates.as_ref()?;
        let start = start.operand_view();
        if start.word32_constant().is_some() {
            return None;
        }
        let bound = self
            .assumptions
            .checked_order_bounds
            .sole_symbolic_signed_lower_bound(start)?;
        let [lower, upper] = &bound.operands;
        let graph = &self.index.graph;
        if !graph.are_int32_equal(upper.operand_view(), start) {
            return None;
        }
        // A direct i < j can name the residual at i + 1. This only
        // nominates an occurrence; the caller still checks its coverage.
        let address = graph.register_indexed_address(
            base,
            lower.operand_view(),
            bound.relation == Relation::Less,
            self.range.element_width(),
        );
        let class = graph.address_class(address);
        let bucket = self.index.points.classes.get(&class)?;
        let entries = if self.owned || !bucket.owners.is_empty() {
            &bucket.owners
        } else {
            &bucket.entries
        };
        if entries.len() != 1 {
            return None;
        }
        entries.iter().next().copied()
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.iter().count()
    }

    pub(super) fn iter(&self) -> Box<dyn Iterator<Item = ResourceEntryId> + '_> {
        let index = &self.index;
        let graph = &index.graph;
        let range = &self.range;
        let owned = self.owned;
        let mut streams: Vec<Box<dyn Iterator<Item = ResourceEntryId> + '_>> = Vec::new();
        // Exact typed footprints need no publication or equality inference.
        // This also supports explicitly supplied, unpublished symbolic inputs.
        if let Some(entries) = index
            .resources
            .index
            .by_resource
            .get(&Resource::Memory(range.clone()))
        {
            streams.push(Box::new(entries.clone().owned_values()));
        }
        if index.points_initialized
            && let Some(class) = index.query.footprint
            && let Some(entries) = index.symbolic.footprint_entries(class, owned)
        {
            streams.push(Box::new(entries.owned_values()));
        }
        if index.points_initialized
            && let Some(entries) =
                index
                    .symbolic
                    .relative_entries(range, owned, &index.query, &index.graph)
        {
            streams.push(entries);
        }
        let start_pointer = range.start_pointer();
        let end_pointer = range.end_pointer();
        if let (Some(point), Some(limit)) = (
            index.interval_point(&start_pointer),
            index.interval_point(&end_pointer),
        ) && point.representative == limit.representative
            && limit
                .offset
                .constant_difference(&point.offset)
                .is_some_and(|bytes| bytes > 0)
            && let Some(bucket) = index.addresses.classes.get(&point.representative)
            && let (Some(start), Some(end)) = (
                point.offset.checked_add(&bucket.origin),
                limit.offset.checked_add(&bucket.origin),
            )
        {
            let intervals = if owned {
                &bucket.write_intervals
            } else {
                &bucket.read_intervals
            };
            // Check whole-span suppliers before the fragment frontier. Otherwise
            // a late owner can be hidden behind arbitrarily many short views.
            streams.push(Box::new(intervals.covering(
                &AddressCoordinate(start.clone()),
                &AddressCoordinate(end.clone()),
            )));
            if let Some(after) = start.checked_add(&AffineOffset::constant(1)) {
                streams.push(Box::new(intervals.covering(
                    &AddressCoordinate(start.clone()),
                    &AddressCoordinate(after),
                )));
            }
            for kind in std::iter::once(AddressKind::OwnedStart)
                .chain((!owned).then_some(AddressKind::ViewedStart))
            {
                let entries = bucket.entries.clone();
                let mut cursor = (kind.clone(), AddressCoordinate(start.clone()));
                let mut current = entries
                    .get(&cursor)
                    .cloned()
                    .unwrap_or_default()
                    .owned_values();
                let end = end.clone();
                streams.push(Box::new(std::iter::from_fn(move || {
                    loop {
                        if let Some(entry) = current.next() {
                            return Some(entry);
                        }
                        let (next, values) = entries.get_greater_than(&cursor)?;
                        if next.0 != kind
                            || !end
                                .constant_difference(&next.1.0)
                                .is_some_and(|distance| distance > 0)
                        {
                            return None;
                        }
                        crate::instrumentation::record_deterministic_work(1);
                        cursor = next.clone();
                        current = values.clone().owned_values();
                    }
                })));
            }
        }
        if index.points_initialized
            && let Some((bound_base, bound_start)) = &self.bound_coordinates
            // Shared literals (especially zero) have unrelated bound neighbors.
            // Constant queries use geometric indexes, never that neighborhood.
            && bound_start.operand_view().word32_constant().is_none()
        {
            // An indexed lower-bound premise names a possible residual start.
            // i < j selects the unique start at i+1; i+1 <= j names it directly.
            // This visits only bounds incident to the query, never resource
            // spellings or a block's holdings. Coverage still checks authority.
            streams.push(Box::new(
                self.assumptions
                    .signed_order_bound_views(bound_start.operand_view())
                    .filter_map(move |(endpoint, lower, strict, forward)| {
                        crate::instrumentation::record_deterministic_work(1);
                        if forward || !graph.are_int32_equal(endpoint, bound_start.operand_view()) {
                            return None;
                        }
                        let address = graph.register_indexed_address(
                            bound_base,
                            lower,
                            strict,
                            range.element_width(),
                        );
                        let class = graph.address_class(address);
                        let bucket = index.points.classes.get(&class)?;
                        let suppliers = if !bucket.owners.is_empty() {
                            &bucket.owners
                        } else if !owned {
                            &bucket.entries
                        } else {
                            return None;
                        };
                        (suppliers.len() == 1)
                            .then(|| *suppliers.iter().next().expect("unique bound supplier"))
                    }),
            ));
        }
        if index.points_initialized {
            let paired = self.index.clone();
            let requested = range.clone();
            let assumptions = self.assumptions.clone();
            // Fragments are chained from the request's start address to its
            // end: in 32-bit element coordinates for an `Int32` range, and at
            // the range's own start and end pointers for a wide one.
            let (mut cursor, target) = if range.has_wide_bounds() {
                (Some(range.start_pointer()), Some(range.end_pointer()))
            } else {
                (
                    memory_candidate_coordinate(range, range.start_operand()).map(
                        |(base, start)| {
                            base.offset_by_shared_elements(start, range.element_width())
                        },
                    ),
                    memory_candidate_coordinate(range, range.end_operand()).map(|(base, end)| {
                        base.offset_by_shared_elements(end, range.element_width())
                    }),
                )
            };
            let mut visited = BTreeSet::new();
            streams.push(Box::new(std::iter::from_fn(move || {
                let pointer = cursor.take()?;
                if paired.graph.are_equal(&pointer, target.as_ref()?) {
                    return None;
                }
                let address = paired.graph.register_address(&pointer);
                let class = paired.graph.address_class(address);
                let bucket = paired.points.classes.get(&class)?;
                let suppliers = if !bucket.owners.is_empty() {
                    &bucket.owners
                } else if !owned {
                    &bucket.entries
                } else {
                    return None;
                };
                // No choice/search among overlapping symbolic fragment starts.
                if suppliers.len() != 1 {
                    return None;
                }
                let entry = *suppliers.iter().next()?;
                if !visited.insert(entry) {
                    return None;
                }
                let available = paired.resources.facts.get(&entry)?.memory_range()?;
                let mut aligned = available.clone();
                aligned.base = paired
                    .graph
                    .pointer_at_base(available.base(), requested.base())?;
                // Only follow an endpoint after ordinary coverage establishes
                // that this selected fragment belongs to the explicit request.
                // A larger supplier is still delivered for direct entailment,
                // but cannot start a walk outside the requested footprint.
                if super::resource_algebra::memory_range_covers(&requested, &aligned, &assumptions)
                {
                    cursor = if available.has_wide_bounds() {
                        Some(aligned.end_pointer())
                    } else if requested.has_wide_bounds()
                        && let Some((root, _start, end)) =
                            super::resource_algebra::wide_normalization_form(available)
                    {
                        // A window at a 64-bit index ends where its wide
                        // neighbour starts, spelled as that neighbour is.
                        Some(address_at_wide_index(&root, end, available.element_width()))
                    } else {
                        memory_candidate_coordinate(available, available.end_operand()).map(
                            |(base, end)| {
                                base.offset_by_shared_elements(end, available.element_width())
                            },
                        )
                    };
                }
                Some(entry)
            })));
        }
        if index.points_initialized
            && let Some(entry) = self.sole_joined_start_supplier()
        {
            streams.push(Box::new(std::iter::once(entry)));
        }
        let mut entries = streams.into_iter().flatten().peekable();
        let sole = if entries.peek().is_none() && index.points_initialized {
            index
                .query
                .sole_access_supplier(&index.symbolic, &start_pointer, owned)
                .or_else(|| ResourceContext::sole_affine_supplier(index, &start_pointer, owned))
        } else {
            None
        };
        let mut seen = BTreeSet::new();
        let beside = [Self::owner_by_edge, Self::one_sided_owner]
            .into_iter()
            .filter(|_| index.points_initialized)
            .filter_map(|select| select(self));
        Box::new(entries.chain(sole).chain(beside).filter(move |entry| {
            seen.insert(*entry)
                && (!owned
                    || index.resources.facts.get(entry).is_some_and(|fact| {
                        fact.owned_quantity_stored().is_some_and(|quantity| {
                            super::resource_algebra::stored_quantity_is_positive(
                                quantity,
                                &self.assumptions,
                            )
                        })
                    }))
        }))
    }
}
impl MemoryFactCandidates {
    /// Restate one selected supplier in the query's checked byte coordinates.
    /// This uses the same query-local graph as requirement alignment; it does
    /// not publish an equality or change object provenance/validity metadata.
    pub(super) fn supplier_at_base(
        &self,
        entry: ResourceEntryId,
        base: &Address,
    ) -> Option<ResourceFact> {
        let fact = self.index.resources.facts.get(&entry)?;
        let available = fact.memory_range()?;
        let mut range = available.clone();
        range.base = if available.has_wide_bounds() {
            self.index
                .graph
                .pointer_at_base_with_wide_index(available.base(), base)?
        } else {
            self.index.graph.pointer_at_base(available.base(), base)?
        };
        Some(match fact {
            ResourceFact::Own(_, quantity) => {
                ResourceFact::Own(Resource::Memory(range), quantity.clone())
            }
            ResourceFact::View(_) => ResourceFact::View(Resource::Memory(range)),
        })
    }

    /// One owned occurrence starting at this exact address class. Ambiguity
    /// declines the binary composition rule; no candidate list is inspected.
    pub(super) fn sole_owned_start(&self, pointer: &Address) -> Option<ResourceEntryId> {
        crate::instrumentation::record_deterministic_work(1);
        if !self.index.points_initialized {
            return None;
        }
        let address = self.index.graph.register_address(pointer);
        let class = self.index.graph.address_class(address);
        let owners = &self.index.points.classes.get(&class)?.owners;
        (owners.len() == 1).then(|| *owners.iter().next().expect("one owner"))
    }

    /// The one owned occurrence that starts at `pointer`, else at the same
    /// place spelled with its constant apart: `(a + i)[1..2]` starts where
    /// `a[0..i + 1]` ends. At most three lookups. The caller's join checks
    /// that the two meet.
    pub(super) fn sole_owned_start_beside(&self, pointer: &Address) -> Option<ResourceEntryId> {
        self.sole_owned_start(pointer).or_else(|| {
            if !self.index.points_initialized {
                return None;
            }
            let (root, distance) = crate::kernel::equality_graph::AffineOffset::edge_key(pointer)?;
            let address = self.index.graph.register_address(&root);
            let class = self.index.graph.address_class(address);
            self.index
                .symbolic
                .sole_start_edge(class, distance)
                .or_else(|| {
                    let distance = AddressOffset::constant(i64::try_from(distance).ok()?);
                    let apart = AddressOffset::add(root.offset.clone(), distance);
                    self.sole_owned_start(&root.with_offset(apart))
                })
        })
    }

    /// The one owned occurrence whose symbolic end lies at `pointer`:
    /// `a[0..i]` ends where a returned `(a + i)[0..1]` starts. One lookup.
    /// The caller's join checks that the two meet.
    pub(super) fn sole_owned_end_beside(&self, pointer: &Address) -> Option<ResourceEntryId> {
        crate::instrumentation::record_deterministic_work(1);
        if !self.index.points_initialized {
            return None;
        }
        let (root, distance) = crate::kernel::equality_graph::AffineOffset::edge_key(pointer)?;
        let address = self.index.graph.register_address(&root);
        let class = self.index.graph.address_class(address);
        self.index.symbolic.sole_end_edge(class, distance)
    }

    pub(super) fn requirement(
        &self,
        entry: ResourceEntryId,
        fact: &ResourceFact,
    ) -> Option<ResourceFact> {
        let range = fact.memory_range()?;
        let available = self.index.resources.facts.get(&entry)?.memory_range()?;
        let base = if available.has_wide_bounds() {
            self.index
                .graph
                .pointer_at_base_with_wide_index(range.base(), available.base())?
        } else {
            self.index
                .graph
                .pointer_at_base(range.base(), available.base())?
        };
        let mut range = range.clone();
        range.base = base;
        Some(match fact {
            ResourceFact::Own(_, quantity) => {
                ResourceFact::Own(Resource::Memory(range), quantity.clone())
            }
            ResourceFact::View(_) => ResourceFact::View(Resource::Memory(range)),
        })
    }
}

#[derive(Clone, Copy)]
enum MemoryQuery<'a> {
    Address(&'a Address),
    Footprint(&'a MemoryRange),
}

pub(super) enum ConstantOwnedOverlap {
    Unsupported,
    Clear,
    Overlap(ResourceEntryId),
}
/// Before the resource delta is applied, keep terms. Afterward, only
/// the resolved coordinates belong to this query's index snapshot.
#[derive(Clone, Default)]
struct QueryCoordinates<T> {
    classes: std::collections::BTreeMap<Address, T>,
    additive: Option<Address>,
    footprint: Option<u64>,
}

type PreparedQuery = QueryCoordinates<u64>;

impl QueryCoordinates<RegisteredAddress> {
    fn register_address(&mut self, graph: &EqualityGraph, pointer: &Address) -> RegisteredAddress {
        use std::collections::btree_map::Entry;
        let mut pending = vec![AddressOffset::constant(0), pointer.offset.clone()];
        while let Some(offset) = pending.pop() {
            let part = pointer.with_offset(offset.clone());
            let Entry::Vacant(entry) = self.classes.entry(part) else {
                continue;
            };
            if let OffsetView::Add(left, right) = offset.view() {
                pending.push(left.clone());
                pending.push(right.clone());
            }
            let address = graph.register_address(entry.key());
            entry.insert(address);
        }
        self.classes[pointer]
    }

    // Registering resource endpoints can merge earlier query classes.
    fn resolve(self, graph: &EqualityGraph) -> PreparedQuery {
        PreparedQuery {
            classes: self
                .classes
                .into_iter()
                .map(|(pointer, term)| (pointer, graph.address_class(term)))
                .collect(),
            additive: self.additive,
            footprint: self.footprint.map(|id| graph.address_class_root(id)),
        }
    }
}

impl PreparedQuery {
    fn sole_access_supplier(
        &self,
        symbolic: &symbolic::RangeSupports,
        pointer: &Address,
        owned: bool,
    ) -> Option<ResourceEntryId> {
        let mut pending = vec![pointer.clone()];
        let mut tried_root = false;
        while let Some(part) = pending.pop() {
            if let Some(entry) = symbolic.sole_base(self.class(&part)?, owned) {
                return Some(entry);
            }
            if let OffsetView::Add(left, right) = part.offset.view() {
                pending.push(part.with_offset(right.clone()));
                pending.push(part.with_offset(left.clone()));
            } else if !tried_root {
                // Preserve the original depth-first priority of the zero base.
                tried_root = true;
                let root = pointer.with_offset(AddressOffset::constant(0));
                if let Some(entry) = symbolic.sole_base(self.class(&root)?, owned) {
                    return Some(entry);
                }
            }
        }
        None
    }

    fn class(&self, pointer: &Address) -> Option<u64> {
        self.classes.get(pointer).copied()
    }
}

impl MemoryQuery<'_> {
    fn register(self, graph: &EqualityGraph) -> QueryCoordinates<RegisteredAddress> {
        let mut query = QueryCoordinates {
            classes: Default::default(),
            additive: None,
            footprint: None,
        };
        match self {
            Self::Address(pointer) => {
                let term = query.register_address(graph, pointer);
                if !matches!(pointer.offset.view(), OffsetView::Add(_, _))
                    && let Some(alias) = graph.additive_address_for_term(pointer, term)
                {
                    query.register_address(graph, &alias);
                    query.additive = Some(alias);
                }
            }
            Self::Footprint(range) => {
                query.register_address(graph, range.base());
                let start = query.register_address(graph, &range.start_pointer());
                let end = query.register_address(graph, &range.end_pointer());
                query.footprint = Some(graph.register_footprint(start, end));
            }
        }
        query
    }
}

mod ownership_boundary;

impl ResourceContext {
    /// The raw producer already maintains interval trees and origin counts.
    /// When every held owner is in this exact block and has this exact origin,
    /// no graph preparation or alias recovery is needed. Other blocks remain
    /// unsupported here: a loaded query can acquire a cross-block definition.
    pub(super) fn structural_owned_overlap(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> ConstantOwnedOverlap {
        use ConstantOwnedOverlap::*;
        let Some(range) = fact.memory_own_range() else {
            return Unsupported;
        };
        if self.storage.index.boundary_private_entries.len()
            == self.storage.index.boundary_memory_count
            && self
                .storage
                .index
                .boundary_private_registry
                .as_ref()
                .is_some_and(|registry| {
                    std::sync::Arc::ptr_eq(
                        registry,
                        &super::super::never_address_taken_locals_key(),
                    )
                })
            && assumptions
                .equality_graph
                .admitted
                .local_pointer_aliases
                .is_empty()
            && matches!(
                range.base().base,
                AddressBase::Symbolic(_)
                    | AddressBase::Load(_)
                    | AddressBase::SliceData(_)
                    | AddressBase::FunctionSymbolic(_)
                    | AddressBase::ExternalArgument
                    | AddressBase::ExternalObject(_)
            )
        {
            return Clear;
        }
        let blocks = &self.storage.index.owned_memory_by_block;
        let physical_automatic_frame = self.storage.index.owned_automatic_memory_by_block.len()
            == blocks.len()
            && !blocks.contains_key(&AddressBase::ContractResult)
            && !blocks.contains_key(&AddressBase::ContractException);
        if physical_automatic_frame
            && matches!(
                range.base().base,
                AddressBase::Load(_) | AddressBase::Symbolic(_)
            )
        {
            let graph = graph_for_memory_query(assumptions, range.base());
            let anchor = graph.storage_address(range.base());
            if anchor.base != range.base().base
                && !blocks.contains_key(&anchor.base)
                && graph.affine_addresses_complete(&anchor.base)
                && matches!(
                    anchor.base,
                    AddressBase::Heap(_)
                        | AddressBase::Temporary(_)
                        | AddressBase::Concrete(_)
                        | AddressBase::AutomaticLocal { .. }
                        | AddressBase::StaticObject { .. }
                        | AddressBase::AggregateReturn { .. }
                        | AddressBase::ExternalArgument
                        | AddressBase::ExternalObject(_)
                )
            {
                return Clear;
            }
        }
        if physical_automatic_frame
            && matches!(
                range.base().base,
                AddressBase::ExternalArgument
                    | AddressBase::ExternalObject(_)
                    | AddressBase::Heap(_)
                    | AddressBase::Temporary(_)
            )
        {
            return Clear;
        }
        let aliases = assumptions.has_address_base_aliases();
        if matches!(range.base().base, AddressBase::StringLiteral { .. }) {
            return Unsupported;
        }
        let Some((origin, start, end)) =
            super::resource_algebra::constant_memory_coordinates(range)
        else {
            return Unsupported;
        };
        if start >= end {
            return Clear;
        }
        let blocks = &self.storage.index.owned_memory_by_block;
        // With one owner block we can translate the query once, even when
        // the caller forked before the owners registered their addresses.
        // Require the constant interval index to cover the entire block.
        let translated = if aliases && blocks.len() == 1 && blocks.get(&origin.base).is_none() {
            let (block, entries) = blocks.iter().next().expect("single owner block");
            assumptions
                .equality_graph
                .pointer_in_block(&origin, block)
                .and_then(|base| {
                    super::resource_algebra::translated_byte_coordinates(&base, start, end)
                })
                .filter(|(base, _, _)| {
                    self.storage
                        .index
                        .concrete_memory_by_base
                        .get(&(base.clone(), true))
                        .copied()
                        == Some(entries.len())
                })
        } else {
            None
        };
        let single_block = translated.is_some();
        let (origin, start, end) = translated.unwrap_or((origin, start, end));
        // All nominal allocation identities are mutually distinct. The count
        // is producer-maintained; no differently spelled symbolic pointer is
        // treated as a distinct allocation by this shortcut.
        let nominal_frame = self.storage.index.boundary_non_nominal_count == 0
            && super::resource_algebra::nominal_ownership_block(&origin.base);
        let block_members = blocks.get(&origin.base).map_or(0, ResourceEntryIds::len);
        let root_members = self
            .storage
            .index
            .owned_memory_by_root
            .get(&super::resource_algebra::memory_base_root(range.base()))
            .map_or(0, ResourceEntryIds::len);
        let covered =
            (nominal_frame || !aliases && blocks.len() == 1) && root_members == block_members;
        if block_members == 0 {
            return if nominal_frame { Clear } else { Unsupported };
        }
        if let Some(entry) = self
            .storage
            .index
            .constant_owned_intervals
            .overlap(&origin, start, end)
        {
            return if self
                .storage
                .facts
                .get(&entry)
                .expect("selected constant owner")
                .owned_quantity_stored()
                .is_some_and(|quantity| {
                    super::resource_algebra::stored_quantity_is_positive(quantity, assumptions)
                }) {
                Overlap(entry)
            } else {
                Unsupported
            };
        }
        let complete = self
            .storage
            .index
            .concrete_memory_by_base
            .get(&(origin, true))
            .copied()
            == Some(root_members);
        if single_block || (covered && complete) {
            Clear
        } else {
            Unsupported
        }
    }

    /// A symbolic query may use an enclosing interval established by direct
    /// indexed endpoint bounds. Disjointness of that envelope is sufficient;
    /// an intersecting envelope is a miss, never invented overlap evidence.
    fn bounded_owned_overlap(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> ConstantOwnedOverlap {
        use ConstantOwnedOverlap::*;
        let Some(range) = fact.memory_own_range() else {
            return Unsupported;
        };
        let Some([start, end]) = range.int32_stored_bounds() else {
            return Unsupported;
        };
        let bound = |term| int32_bound_interval(term, assumptions);
        let (Some((start_lo, start_hi)), Some((end_lo, end_hi))) = (bound(start), bound(end))
        else {
            return Unsupported;
        };
        if start_lo > start_hi || end_lo > end_hi {
            return Unsupported;
        }
        let (Ok(start), Ok(end)) = (i32::try_from(start_lo), i32::try_from(end_hi)) else {
            return Unsupported;
        };
        let envelope = ResourceFact::own_memory(MemoryRange::new_with_element_width(
            range.base().clone(),
            &crate::kernel::KernelTerm::int32_literal(start as u32),
            &crate::kernel::KernelTerm::int32_literal(end as u32),
            range.element_width(),
        ));
        match self.constant_owned_overlap(&envelope, assumptions) {
            Clear => Clear,
            Overlap(entry) if start_lo == start_hi && end_lo == end_hi => Overlap(entry),
            Overlap(_) | Unsupported => Unsupported,
        }
    }

    /// Decide overlap from producer-maintained structural intervals or a
    /// published complete address-class index. Symbolic query bounds can
    /// establish a constant enclosing interval. Unsupported is an explicit
    /// fragment miss, never absence of overlap or an implicit search.
    pub(super) fn constant_owned_overlap(
        &self,
        fact: &ResourceFact,
        assumptions: &PureFactContext,
    ) -> ConstantOwnedOverlap {
        use ConstantOwnedOverlap::*;
        let Some(range) = fact.memory_own_range() else {
            return Unsupported;
        };
        if !fact
            .owned_quantity()
            .is_some_and(|quantity| (quantity as i32) > 0)
        {
            return Unsupported;
        }
        if self.flat_owned_memory_ranges().is_empty() {
            return Clear;
        }
        if super::resource_algebra::constant_memory_coordinates(range)
            .is_some_and(|(_, start, end)| start >= end)
        {
            return Clear;
        }
        if matches!(range.base().base, AddressBase::StringLiteral { .. }) {
            return Unsupported;
        }
        if let decided @ (Clear | Overlap(_)) = self.structural_owned_overlap(fact, assumptions) {
            return decided;
        }
        // A singleton is a bounded source, even when its endpoints are symbolic.
        // Exact bases and widths put both intervals in the same coordinates;
        // only written endpoint equality or direct indexed order is needed.
        // Do not iterate a larger base bucket looking for this special case.
        if self.flat_owned_memory_ranges().len() == 1 {
            let (held, ()) = self
                .flat_owned_memory_ranges()
                .iter()
                .next()
                .expect("singleton owner");
            if assumptions.contains_known(&Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(held.clone())),
                right: Box::new(Resource::Memory(range.clone())),
            }) {
                return Clear;
            }
            // A singleton supplies both explicit operands. Register their
            // checked read definitions and footprint endpoints locally, never
            // prepare or enumerate an ambient resource input. A complete
            // class miss is the same negative check a published index makes.
            if matches!(range.base().base, AddressBase::Load(_)) {
                let mut selected = assumptions.clone();
                selected.equality_graph = graph_for_memory_query(assumptions, held.base()).into();
                selected.equality_graph = graph_for_memory_query(&selected, range.base()).into();
                let graph = &selected.equality_graph;
                MemoryQuery::Footprint(held).register(graph);
                MemoryQuery::Footprint(range).register(graph);
                if let (Some(left_start), Some(left_end), Some(right_start), Some(right_end)) = (
                    graph.canonical_pointer(&held.start_pointer()),
                    graph.canonical_pointer(&held.end_pointer()),
                    graph.canonical_pointer(&range.start_pointer()),
                    graph.canonical_pointer(&range.end_pointer()),
                ) && left_start.representative == left_end.representative
                    && right_start.representative == right_end.representative
                    && left_start.representative != right_start.representative
                    && graph.affine_addresses_complete(&left_start.representative)
                    && graph.affine_addresses_complete(&right_start.representative)
                {
                    return Clear;
                }
            }
            // Existing structural storage separation needs no alias walk or
            // prepared graph, and is independent of interval endpoints.
            if held.base().blocks_proven_distinct(range.base()) {
                return Clear;
            }
            let selected_entry = || {
                self.storage
                    .index
                    .owned_memory_by_block
                    .get(&held.base().base)
                    .and_then(|entries| entries.iter().next())
                    .copied()
            };
            if let (
                Some((left_origin, left_start, left_end)),
                Some((right_origin, right_start, right_end)),
            ) = (
                super::resource_algebra::constant_memory_coordinates(held),
                super::resource_algebra::constant_memory_coordinates(range),
            ) && left_origin == right_origin
            {
                if left_start >= left_end
                    || right_start >= right_end
                    || left_end <= right_start
                    || right_end <= left_start
                {
                    return Clear;
                }
                if let Some(entry) = selected_entry() {
                    return Overlap(entry);
                }
            }
            // Register only the two explicit ranges, never the ambient frame.
            let graph = &assumptions.equality_graph;
            let held_class = graph.register_range_footprint(held);
            let query_class = graph.register_range_footprint(range);
            let nonempty = |range: &MemoryRange| {
                if read_span(&ResourceFact::own_memory(range.clone()))
                    .is_some_and(|bytes| bytes > 0)
                {
                    return true;
                }
                let Some([start, end]) = range.int32_stored_bounds() else {
                    return false;
                };
                if assumptions.exact_written_condition_value(
                    &StoredConditionTerm::word32_compare_views(
                        MachineIntegerType::Int32,
                        CompareRelation::LessThan,
                        [start.operand_view(), end.operand_view()],
                    ),
                ) == Some(true)
                {
                    return true;
                }
                let interval = |term| int32_bound_interval(term, assumptions);
                matches!((interval(start), interval(end)), (Some((_, upper)), Some((lower, _))) if upper < lower)
            };
            if graph.address_class_root(held_class) == graph.address_class_root(query_class)
                && nonempty(held)
                && nonempty(range)
                && let Some(entry) = selected_entry()
            {
                return Overlap(entry);
            }
            if let (Some(ls), Some(le), Some(rs), Some(re)) = (
                graph.canonical_pointer(&held.start_pointer()),
                graph.canonical_pointer(&held.end_pointer()),
                graph.canonical_pointer(&range.start_pointer()),
                graph.canonical_pointer(&range.end_pointer()),
            ) && ls.representative == le.representative
                && ls.representative == rs.representative
                && ls.representative == re.representative
            {
                let left_end = le.offset.constant_difference(&rs.offset);
                let right_end = re.offset.constant_difference(&ls.offset);
                let left_length = le.offset.constant_difference(&ls.offset);
                let right_length = re.offset.constant_difference(&rs.offset);
                if left_length.is_some_and(|length| length <= 0)
                    || right_length.is_some_and(|length| length <= 0)
                {
                    return Clear;
                }
                if left_end.is_some_and(|end| end <= 0) || right_end.is_some_and(|end| end <= 0) {
                    return Clear;
                }
                if left_length.is_some_and(|length| length > 0)
                    && right_length.is_some_and(|length| length > 0)
                    && left_end.is_some_and(|end| end > 0)
                    && right_end.is_some_and(|end| end > 0)
                    && let Some(entry) = selected_entry()
                {
                    return Overlap(entry);
                }
            }
            if held.base() == range.base()
                && held.element_width() == range.element_width()
                && let (Some([left_start, left_end]), Some([right_start, right_end])) =
                    (held.int32_stored_bounds(), range.int32_stored_bounds())
                && (direct_endpoint_separation(left_end, right_start, assumptions)
                    || direct_endpoint_separation(right_end, left_start, assumptions))
            {
                return Clear;
            }
        }
        let Some(span) = read_span(fact) else {
            // This recursive query has constant endpoints and cannot repeat
            // the symbolic-bound route.
            return self.bounded_owned_overlap(fact, assumptions);
        };
        // The memory algebra deliberately permits pooling of equal-content
        // string literal descriptions. Keep that policy on its existing path.
        if matches!(range.base().base, AddressBase::StringLiteral { .. }) {
            return Unsupported;
        }
        if MemoryFrames::get(&assumptions.equality_graph, &self.storage).is_none() {
            return Unsupported;
        }
        crate::instrumentation::record_deterministic_work(1);
        // Only the selected base can introduce a read definition: constant
        // endpoints add byte displacements, not a new footprint theorem.
        // A prepared lineage applies its equality/resource delta; this query
        // never registers a cold ambient input.
        let index = self.memory_query_in_graph(
            &assumptions.equality_graph,
            MemoryQuery::Address(range.base()),
        );
        if !index.points_initialized
            || index.addresses.incomplete
            || !std::sync::Arc::ptr_eq(&index.resources, &self.storage)
            || index.graph.input_key() != assumptions.equality_graph.input_key()
        {
            return Unsupported;
        }
        let Some(start) = index.graph.canonical_pointer(&range.start_pointer()) else {
            return Unsupported;
        };
        let Some(end) = index.graph.canonical_pointer(&range.end_pointer()) else {
            return Unsupported;
        };
        if start.representative != end.representative
            || !index.graph.affine_addresses_complete(&start.representative)
        {
            return Unsupported;
        }
        let Some(bucket) = index.addresses.classes.get(&start.representative) else {
            return Clear;
        };
        if bucket.general_coordinates != 0 || bucket.write_intervals.len() != bucket.owners.len() {
            return Unsupported;
        }
        let (Some(start), Some(end)) = (
            start.offset.checked_add(&bucket.origin),
            end.offset.checked_add(&bucket.origin),
        ) else {
            return Unsupported;
        };
        if !start.is_constant()
            || !end.is_constant()
            || end.constant_difference(&start) != Some(i128::from(span))
        {
            return Unsupported;
        }
        match bucket
            .write_intervals
            .first_overlap(&AddressCoordinate(start), &AddressCoordinate(end))
        {
            Some(entry) => Overlap(entry),
            None => Clear,
        }
    }

    #[cfg(test)]
    pub(in crate::kernel) fn observe_composite_context(&self) {
        projection_tests::record_context(self);
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn memory_write_selection_is_known_for_test(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> bool {
        let pointer = range.start_pointer();
        self.write_access(&pointer, range.element_width(), assumptions)
            .is_some()
            && self.memory_write_range(&pointer, range.element_width(), assumptions) == Some(range)
    }

    /// Select a retained call-frame member through already published address
    /// classes. Permission selection supplies candidates and coordinates;
    /// physical framing still checks the complete original byte interval.
    /// Raw inputs have no class payload and must not bootstrap a graph while
    /// an assumption-free memory walk is only trying to name its read.
    pub(in crate::kernel) fn kept_range_via_address_class(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
        include_views: bool,
    ) -> Option<&MemoryRange> {
        // A view-only frame can answer an explicit base or an admitted alias
        // in the caller's structural lookup. Do not resolve an opaque pointer
        // read merely to discover whether its pointee might have a supplier.
        if self.flat_owned_memory_ranges().is_empty()
            && (matches!(
                &pointer.base,
                AddressBase::Load(_) | AddressBase::SliceData(_)
            ) || matches!(&pointer.base, AddressBase::Symbolic(variable)
                    if crate::kernel::is_load_variable(variable)))
        {
            return None;
        }
        let published = self
            .memory_equalities
            .lock()
            .expect("memory equality index")
            .published
            .clone()?;
        let select = |entries: SelectedMemoryAccess, needs_current_equality: bool| {
            let entry = entries.entry();
            crate::instrumentation::record_deterministic_work(1);
            let fact = self.storage.facts.get(&entry)?;
            let range = (if include_views {
                fact.memory_range()
            } else {
                fact.memory_own_range()
            })?;
            if fact.owned_quantity_stored().is_some_and(|quantity| {
                !super::resource_algebra::stored_quantity_is_positive(quantity, assumptions)
            }) {
                return None;
            }
            let address = entries.address()?;
            if needs_current_equality && !assumptions.pointers_known_equal(pointer, &address) {
                return None;
            }
            if assumptions.kept_range_holds_access(range, &address, bytes) {
                return Some(range);
            }
            None
        };
        // Content-addressed call states retain their first frame. Rechecking
        // a proof gives that frame another input lineage, whose class IDs cannot
        // be paired with the retained payload. Its prepared index can still
        // select a spelling; the current graph must establish that equality.
        // A fork can go straight to its ordinary graph-local lookup.
        if std::sync::Arc::ptr_eq(&published.resources, &self.storage)
            && !published
                .graph
                .input_key()
                .shares_origin(assumptions.equality_graph.input_key())
        {
            let mut published = (*published).clone();
            published.query = MemoryQuery::Address(pointer)
                .register(&published.graph)
                .resolve(&published.graph);
            let published = std::sync::Arc::new(published);
            if let Some(entries) =
                Self::indexed_access_entries(&published, pointer, bytes, !include_views)
                    .or_else(|| {
                        Self::partial_start_entries(&published, pointer, bytes, !include_views)
                    })
                    .or_else(|| {
                        Self::relative_access_entries(&published, pointer, bytes, !include_views)
                    })
                && let Some(selected) = (MemoryAccessCandidates {
                    entries,
                    query: pointer.clone(),
                    index: published,
                    preferred_owner: None,
                })
                .select()
                && let Some(range) = select(selected, true)
            {
                return Some(range);
            }
        }
        let candidates = if include_views {
            self.read_access(pointer, bytes, assumptions)
        } else {
            self.write_access(pointer, bytes, assumptions)
        }?;
        select(candidates, false)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn take_memory_input_counts(
        &self,
    ) -> crate::instrumentation::memory_index::Census {
        crate::instrumentation::memory_index::take_for(Some(std::sync::Arc::as_ptr(
            &self.storage.origin,
        ) as usize))
    }

    pub(in crate::kernel) fn needs_memory_registration(&self) -> bool {
        !shape_points::payload_is_empty(&self.storage)
    }

    /// Pair a resource revision with the graph that already registered it.
    /// Producers publish changes before handing the frame to a new scope.
    #[track_caller]
    pub fn admit_memory_input(&self, assumptions: &PureFactContext) {
        let graph = &assumptions.equality_graph;
        let frame = MemoryFrames::get(graph, &self.storage);
        assert!(
            frame.is_some() || !self.needs_memory_registration(),
            "missing resource registration at memory input admission"
        );
        self.retain_memory_index(graph, self.apply_memory_updates(graph, frame, Vec::new()));
    }

    fn retain_memory_index(&self, graph: &CallerGraph, index: PairedMemoryIndex) {
        MemoryFrames::publish(graph, &index);
        let mut pairing = self
            .memory_equalities
            .lock()
            .expect("memory equality index");
        pairing.caller = graph.registration_target();
        pairing.published = Some(std::sync::Arc::new(index));
    }

    /// A detached resource fork cannot write to its parent's graph. Record
    /// the change in its journal until its own producer supplies a caller.
    pub(super) fn advance_memory_after_mutation(&mut self) {
        let pairing = self
            .memory_equalities
            .get_mut()
            .expect("memory equality index");
        let (Some(graph), Some(old)) = (pairing.caller.upgrade(), pairing.published.clone()) else {
            return;
        };
        if let Some(index) = self.updated_memory_index(&old.resources, &graph) {
            MemoryFrames::publish(&graph, &index);
            self.memory_equalities
                .get_mut()
                .expect("memory equality index")
                .published = Some(std::sync::Arc::new(index));
        }
    }

    /// Fork a producer with its premise branch. A plain clone must not
    /// register mutations in the parent. The child can extend only an
    /// empty input or one it inherited, never an unrelated frame.
    pub(in crate::kernel) fn fork_with_equalities(&self, assumptions: &PureFactContext) -> Self {
        let fork = self.clone();
        if shape_points::payload_is_empty(&self.storage) {
            fork.capture_empty_memory_input(assumptions);
        } else {
            fork.advance_prepared_memory_equalities(assumptions);
        }
        fork
    }

    pub(in crate::kernel) fn capture_empty_memory_input(&self, assumptions: &PureFactContext) {
        if shape_points::payload_is_empty(&self.storage) {
            let index = self.apply_memory_updates(&assumptions.equality_graph, None, Vec::new());
            self.retain_memory_index(&assumptions.equality_graph, index);
        }
    }

    /// Advance an existing producer on its own branch. An unrelated graph
    /// has no class payload for this revision and gets no new authority.
    pub(in crate::kernel) fn advance_prepared_memory_equalities(
        &self,
        assumptions: &PureFactContext,
    ) {
        let old = self
            .memory_equalities
            .lock()
            .expect("memory equality index")
            .published
            .clone();
        if let Some(old) = old
            && let Some(index) =
                self.updated_memory_index(&old.resources, &assumptions.equality_graph)
        {
            self.retain_memory_index(&assumptions.equality_graph, index);
        }
    }

    fn memory_query(
        &self,
        assumptions: &PureFactContext,
        pointer: &Address,
    ) -> std::sync::Arc<PairedMemoryIndex> {
        // Bring the caller's own graph up to date first. A frame registered
        // only in the query-local copy would be built again by every query.
        self.memory_frame(&assumptions.equality_graph);
        let selected = graph_for_memory_query(assumptions, pointer);
        let graph = if selected.input_key() == assumptions.equality_graph.input_key() {
            &*assumptions.equality_graph
        } else {
            &selected
        };
        self.memory_query_in_graph(graph, MemoryQuery::Address(pointer))
    }

    /// Register only the selected terms. Look up the immutable revision in
    /// this graph, never in a last-used graph stored by another branch.
    fn memory_query_in_graph(
        &self,
        graph: &EqualityGraph,
        query: MemoryQuery<'_>,
    ) -> std::sync::Arc<PairedMemoryIndex> {
        #[cfg(any(test, feature = "test-support"))]
        let _query = crate::instrumentation::memory_index::query();
        let coordinates = query.register(graph);
        let mut index = if let Some(index) = self.current_memory_index(graph) {
            index
        } else if shape_points::payload_is_empty(&self.storage) {
            // Frames are keyed by change history, which an input nothing was
            // added to does not have. Its index is complete all the same.
            self.apply_memory_updates(graph, None, Vec::new())
        } else {
            // A raw frame has only structural coordinates. A positive
            // nomination is checked against the live fact by the consumer.
            PairedMemoryIndex {
                query: Default::default(),
                resources: self.storage.clone(),
                graph: graph.clone(),
                addresses: self.storage.index.memory_addresses.clone(),
                points: Default::default(),
                shapes: Default::default(),
                symbolic: Default::default(),
                points_initialized: false,
            }
        };
        index.query = coordinates.resolve(&index.graph);
        std::sync::Arc::new(index)
    }

    /// This revision's index with every equality of `graph` applied. The
    /// graph keeps the result, so each equality is applied once.
    fn current_memory_index(&self, graph: &EqualityGraph) -> Option<PairedMemoryIndex> {
        let frame = self.memory_frame(graph)?;
        let cursor = frame.cursor;
        let index = self.apply_memory_updates(graph, Some(frame), Vec::new());
        if cursor != index.graph.class_cursor() {
            MemoryFrames::publish(graph, &index);
        }
        Some(index)
    }

    /// Commit only the resource changes checked in a temporary fork.
    /// Use the receiving branch's registered input, never the temporary
    /// fork's assumptions, class numbers or retained resource snapshot.
    pub fn publish_memory_changes_from(&self, previous: &Self, assumptions: &PureFactContext) {
        self.publish_memory_delta(&previous.storage, assumptions);
    }

    pub(super) fn publish_memory_delta(
        &self,
        previous: &std::sync::Arc<ResourceContextStorage>,
        assumptions: &PureFactContext,
    ) {
        let graph = &assumptions.equality_graph;
        if std::sync::Arc::ptr_eq(&self.storage, previous)
            || MemoryFrames::get(graph, &self.storage).is_some()
        {
            // A lookup may have applied the step's equalities only in the
            // copy that evaluated it. Apply them once in the graph that
            // receives the step, or every later step applies them again.
            self.current_memory_index(graph);
            return;
        }
        if let Some(index) = self.updated_memory_index(previous, graph) {
            self.retain_memory_index(&assumptions.equality_graph, index);
        }
    }

    /// This revision's frame in `graph`. When the graph holds only an
    /// earlier revision of the same input, apply the changes since that one
    /// and register the result, so the next lookup finds it. The cost is
    /// those changes. An input the graph never registered gets no frame.
    fn memory_frame(&self, graph: &EqualityGraph) -> Option<std::sync::Arc<RegisteredFrame>> {
        if let Some(frame) = MemoryFrames::get(graph, &self.storage) {
            return Some(frame);
        }
        let (frame, changed) = self.changes_since_registered_frame(graph)?;
        let index = self.apply_memory_updates(graph, Some(frame), changed);
        MemoryFrames::publish(graph, &index);
        MemoryFrames::get(graph, &self.storage)
    }

    fn changes_since_registered_frame(
        &self,
        graph: &EqualityGraph,
    ) -> Option<(std::sync::Arc<RegisteredFrame>, Vec<EntryUpdate<'_>>)> {
        let earliest = MemoryFrames::earliest(graph, &self.storage)?;
        let mut cursor = self.storage.history.as_ref();
        let mut changed = Vec::new();
        loop {
            let change = cursor.filter(|change| change.depth >= earliest)?;
            crate::instrumentation::record_deterministic_work(1);
            if let Some(frame) = MemoryFrames::at(graph, change) {
                changed.reverse();
                return Some((frame, changed));
            }
            if let ResourceChangeKind::Entry { entry, inserted } = change.kind {
                changed.push(EntryUpdate::new(entry, inserted, &change.fact));
            }
            cursor = change.parent.as_ref();
        }
    }

    /// The index of this revision for its producer. `old` is the revision
    /// the producer changed; it matters only when it held no memory, since
    /// an empty input has no frame to continue from.
    fn updated_memory_index(
        &self,
        old: &ResourceContextStorage,
        graph: &EqualityGraph,
    ) -> Option<PairedMemoryIndex> {
        if shape_points::payload_is_empty(&self.storage) {
            return std::sync::Arc::ptr_eq(&old.origin, &self.storage.origin)
                .then(|| self.apply_memory_updates(graph, None, Vec::new()));
        }
        if let Some((frame, changed)) = self.changes_since_registered_frame(graph) {
            return Some(self.apply_memory_updates(graph, Some(frame), changed));
        }
        if !shape_points::payload_is_empty(old)
            || !std::sync::Arc::ptr_eq(&old.origin, &self.storage.origin)
        {
            return None;
        }
        let depth = old.history.as_ref().map_or(0, |change| change.depth);
        let mut cursor = self.storage.history.as_ref();
        let mut changed = Vec::new();
        while !Self::history_tail_is(cursor, old.history.as_ref()) {
            let change = cursor.filter(|c| c.depth > depth)?;
            crate::instrumentation::record_deterministic_work(1);
            if let ResourceChangeKind::Entry { entry, inserted } = change.kind {
                changed.push(EntryUpdate::new(entry, inserted, &change.fact));
            }
            cursor = change.parent.as_ref();
        }
        changed.reverse();
        Some(self.apply_memory_updates(graph, None, changed))
    }

    /// Both the cursor and the buckets come from this graph. Register the
    /// additions first, then move existing buckets by the exposed merges
    /// and file the changed entries once at their final coordinates.
    fn apply_memory_updates(
        &self,
        graph: &EqualityGraph,
        frame: Option<std::sync::Arc<RegisteredFrame>>,
        mut changed: Vec<EntryUpdate<'_>>,
    ) -> PairedMemoryIndex {
        #[cfg(any(test, feature = "test-support"))]
        if frame.is_none() {
            crate::instrumentation::memory_index::record_input(
                std::sync::Arc::as_ptr(&self.storage.origin) as usize,
                changed.len(),
            );
        }
        let mut symbolic = frame
            .as_ref()
            .map(|frame| frame.symbolic.clone())
            .unwrap_or_default();
        for update in &mut changed {
            update.register(graph, &mut symbolic);
        }
        // Seal the same graph version for filing, selection and the next
        // cursor. Later registrations in the caller are the next delta.
        let snapshot = graph.clone();
        let graph = &snapshot;
        let (merges, pointer_merges) = frame
            .as_ref()
            .map(|frame| graph.class_delta(frame.cursor))
            .unwrap_or_default();
        let mut points = frame
            .as_ref()
            .map(|frame| frame.points.clone())
            .unwrap_or_default();
        let mut shapes = frame
            .as_ref()
            .map(|frame| frame.shapes.clone())
            .unwrap_or_default();
        let mut addresses = frame
            .as_ref()
            .map(|frame| frame.addresses.clone())
            .unwrap_or_default();
        for merge in pointer_merges {
            addresses.merge(merge);
        }
        for merge in merges {
            points.merge(merge.moved, merge.kept);
            shapes.merge(merge.moved, merge.kept);
            symbolic.merge(merge.moved, merge.kept);
        }
        for update in changed {
            let EntryUpdate {
                entry,
                insert,
                fact,
                ..
            } = update;
            update.apply(graph, &mut points, &mut shapes, &mut symbolic);
            if let Some(range) = fact.memory_range() {
                addresses.update_in_graph(range, fact.is_own(), entry, insert, graph, fact);
            }
        }
        PairedMemoryIndex {
            query: PreparedQuery::default(),
            resources: self.storage.clone(),
            graph: snapshot,
            addresses,
            points,
            shapes,
            symbolic,
            points_initialized: true,
        }
    }

    /// Tests of the concrete fragment keep unknown distinct from a miss.
    #[cfg(test)]
    pub(super) fn concrete_read_entries(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
    ) -> Option<MemoryAccessCandidates> {
        self.concrete_access_entries(pointer, bytes, assumptions, false)
    }

    fn partial_start_entries(
        index: &PairedMemoryIndex,
        pointer: &Address,
        bytes: u32,
        owned: bool,
    ) -> Option<MemoryAccessEntries> {
        let class = index.query.class(pointer)?;
        if index.points_initialized
            && let Some(bucket) = index.points.classes.get(&class)
        {
            let capacities = if owned {
                &bucket.write_capacities
            } else {
                &bucket.read_capacities
            };
            let bytes = u64::from(bytes);
            if let Some(entries) = capacities.get(&bytes).or_else(|| {
                capacities
                    .get_greater_than(&bytes)
                    .map(|(_, entries)| entries)
            }) {
                return Some(MemoryAccessEntries::Exact(entries.clone().owned_values()));
            }
        }
        None
    }

    /// Select a unique supplier in the query's trusted affine block class.
    /// Cardinality is indexed; the caller must still check exact byte coverage.
    fn sole_affine_supplier(
        index: &PairedMemoryIndex,
        pointer: &Address,
        owned: bool,
    ) -> Option<ResourceEntryId> {
        let point = index.interval_point(pointer)?;
        let bucket = index.addresses.classes.get(&point.representative)?;
        let suppliers = if owned || bucket.owners.len() == 1 {
            &bucket.owners
        } else {
            &bucket.suppliers
        };
        if suppliers.len() != 1 {
            return None;
        }
        let entry = *suppliers.iter().next().expect("sole supplier");
        index.resources.facts.get(&entry)?.memory_range()?;
        Some(entry)
    }

    pub(in crate::kernel) fn intersecting_borrowed_view(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<&MemoryRange> {
        let (entry, _) = self.intersecting_memory_view(range, assumptions)?;
        self.borrowed_memory_member(entry)
    }

    /// Select one overlapping view. Only a context built from the written
    /// entry views establishes independence by construction. In a live
    /// frame the selected occurrence must also carry a borrow.
    pub(in crate::kernel) fn intersecting_memory_view(
        &self,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<(ResourceEntryId, &MemoryRange)> {
        let (_, bytes) = range.known_constant_span(assumptions)?;
        let pointer = range.start_pointer();
        let index = self.memory_query(assumptions, &pointer);
        // An equal pointer can share a start class without sharing the
        // affine interval coordinates. Select at most one occurrence and
        // check the actual bytes below, including for an exact start.
        let same_start = || {
            let class = index.query.class(&pointer)?;
            let entries = &index.points.classes.get(&class)?.entries;
            (entries.len() == 1).then(|| *entries.iter().next().expect("sole start"))
        };
        let interval = || {
            let point = index.interval_point(&pointer)?;
            let bucket = index.addresses.classes.get(&point.representative)?;
            let start = point.offset.checked_add(&bucket.origin)?;
            let end = start.checked_add(&AffineOffset::constant(i128::from(bytes)))?;
            bucket
                .read_intervals
                .first_overlap(&AddressCoordinate(start), &AddressCoordinate(end))
        };
        let entry = interval().or_else(same_start)?;
        let view = self.storage.facts.get(&entry)?.memory_view_range()?;
        // Ignore separation claims from the partition under construction.
        contract_entry_memory_overlap(range, view, assumptions).then_some((entry, view))
    }

    /// One indexed read supplier, or a sole retained supplier in the selected
    /// affine class. Unsupported or ambiguous inputs fail closed; queries never
    /// publish input, retry address spellings, or search a resource frame.
    pub(super) fn read_access(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
    ) -> Option<SelectedMemoryAccess> {
        let mut selected = self
            .access_entries(pointer, bytes, assumptions, false)?
            .select()?;
        // For a zero-based view, prefer the explicitly bounded spelling of
        // this same address. Neither the supplier nor the checked span changes.
        if !selected.source.entries.exact()
            && let Some(range) = selected
                .source
                .index
                .resources
                .facts
                .get(&selected.entry())
                .and_then(ResourceFact::memory_range)
            && range.has_wide_bounds()
            && let (start, end) = range.retained_bounds()
            && start.operand_view().uint64_constant() == Some(0)
            && let Some(aliases) = assumptions
                .equality_graph
                .admitted
                .address_base_aliases
                .get(pointer)
            && let Some(index) = assumptions
                .checked_order_bounds
                .sole_unsigned_index_below(end.operand_view())
        {
            let candidate = range.base().offset_by_typed_elements(
                index.operand_view(),
                range.element_width(),
                true,
                true,
            );
            if aliases.get(&candidate).is_some() {
                selected.bounded_alias = Some(candidate);
            }
        }
        Some(selected)
    }

    // Follow only the query's explicit additive prefixes. The relative
    // interval lookup is indexed by each complete base's checked class.
    fn relative_access_entries(
        index: &PairedMemoryIndex,
        pointer: &Address,
        bytes: u32,
        owned: bool,
    ) -> Option<MemoryAccessEntries> {
        if !index.points_initialized {
            return None;
        }
        let mut base = pointer.clone();
        let mut displacement = 0_i128;
        let bytes = i128::from(bytes);
        let through_equal_sum = || {
            let (root, displacement) = undisplaced_in(&index.graph, pointer);
            let class = index
                .graph
                .address_class(index.graph.register_address(&root));
            let entries = index.symbolic.relative_byte_entries(
                class,
                AddressCoordinate(AffineOffset::constant(displacement)),
                AddressCoordinate(AffineOffset::constant(displacement.checked_add(bytes)?)),
                owned,
            )?;
            let mut entries = entries.peekable();
            entries
                .peek()
                .is_some()
                .then(|| MemoryAccessEntries::Relative(Box::new(entries)))
        };
        loop {
            if let Some(entries) = index.symbolic.relative_byte_entries(
                index.query.class(&base)?,
                AddressCoordinate(AffineOffset::constant(displacement)),
                AddressCoordinate(AffineOffset::constant(displacement.checked_add(bytes)?)),
                owned,
            ) {
                let mut entries = entries.peekable();
                if entries.peek().is_some() {
                    return Some(MemoryAccessEntries::Relative(Box::new(entries)));
                }
            }
            let (prefix, bytes) = match base.offset.view() {
                OffsetView::Add(left, right) => {
                    if let Some(bytes) = right.as_const() {
                        (left.clone(), bytes)
                    } else {
                        let Some(bytes) = left.as_const() else {
                            return through_equal_sum();
                        };
                        (right.clone(), bytes)
                    }
                }
                OffsetView::Constant(bytes) if bytes != 0 => (AddressOffset::constant(0), bytes),
                _ => return through_equal_sum(),
            };
            base.set_offset(prefix);
            displacement = displacement.checked_add(i128::from(bytes))?;
        }
    }

    /// The piece that holds the access where the facts give each of its indices
    /// a value. The index files a piece by the bounds it is written with: one
    /// whose bounds the facts settle must reach the access.
    fn entry_at_known_place(
        index: &PairedMemoryIndex,
        pointer: &Address,
        bytes: u32,
        owned: bool,
        assumptions: &PureFactContext,
    ) -> Option<MemoryAccessEntries> {
        if !index.points_initialized {
            return None;
        }
        let graph = &index.graph;
        let (root, start) = undisplaced_by_known_indices(graph, pointer);
        let end = start.checked_add(bytes.into())?;
        let entry = index
            .symbolic
            .relative_byte_entries(
                graph.address_class(graph.register_address(&root)),
                AddressCoordinate(AffineOffset::constant(start)),
                AddressCoordinate(AffineOffset::constant(end)),
                owned,
            )?
            .next()?;
        let range = index.resources.facts.get(&entry)?.memory_range()?;
        let reaches = range
            .known_constant_span(assumptions)
            .is_none_or(|(at, size)| {
                let base = undisplaced_by_known_indices(graph, range.base()).1;
                let from = base + i128::from(at);
                from <= start && end <= from + i128::from(size)
            });
        reaches.then_some(MemoryAccessEntries::AtKnownPlace(Some(entry)))
    }

    /// The pieces that hold every place the facts leave to `start..end`: with
    /// `i == 2`, `a[i]` is in `a[0..4]` and not in `a[5..6]`. The bounds of the
    /// two indices, and one lookup.
    fn entries_at_bounded_place<'a>(
        index: &'a PairedMemoryIndex,
        start: &Address,
        end: &Address,
        owned: bool,
        assumptions: &PureFactContext,
    ) -> Option<impl Iterator<Item = ResourceEntryId> + use<'a>> {
        use super::memory_state::byte_offset_bounds;

        let object = start.object_base();
        if start.offset_from_base(&object)?.as_const().is_some() {
            return None;
        }
        let (low, _) = byte_offset_bounds(&start.offset_from_base(&object)?, assumptions)?;
        let (_, high) = byte_offset_bounds(&end.offset_from_base(&object)?, assumptions)?;
        let (root, displacement) = undisplaced_in(&index.graph, &object);
        let class = index
            .graph
            .address_class(index.graph.register_address(&root));
        let at = |bytes: i64| {
            displacement
                .checked_add(i128::from(bytes))
                .map(|bytes| AddressCoordinate(AffineOffset::constant(bytes)))
        };
        (low <= high)
            .then(|| {
                index
                    .symbolic
                    .relative_byte_entries(class, at(low)?, at(high)?, owned)
            })
            .flatten()
    }

    fn access_entries(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
        owned: bool,
    ) -> Option<MemoryAccessCandidates> {
        // An admitted footprint at this address already supplies coordinates.
        // Resolve a pointer's recorded read only when the ordinary index has
        // no supplier; otherwise its defining history is unrelated to selection.
        let direct =
            self.memory_query_in_graph(&assumptions.equality_graph, MemoryQuery::Address(pointer));
        let direct_entries =
            Self::indexed_access_entries(&direct, pointer, bytes, owned).and_then(|entries| {
                match entries {
                    MemoryAccessEntries::Intervals(mut entries) => entries
                        .next()
                        .map(|first| MemoryAccessEntries::Prefixed(Some(first), entries)),
                    entries => Some(entries),
                }
            });
        if let Some(entries) = direct_entries {
            return Some(
                MemoryAccessCandidates {
                    entries,
                    query: pointer.clone(),
                    index: direct,
                    preferred_owner: None,
                }
                .prefer_owned_supplier(!owned, bytes),
            );
        }
        let index = self.memory_query(assumptions, pointer);
        // A reference result may capture an interior address without an
        // additive syntax tree. Its checked class retains a producer spelling
        // with that base; use it for indexed supplier selection only.
        let selected_pointer = index.query.additive.as_ref().unwrap_or(pointer);
        // An owner the facts show to reach past the access is not hidden by
        // another one written over the same base.
        let mut covers = false;
        let entries = if let Some(entries) =
            Self::indexed_access_entries(&index, pointer, bytes, owned)
                .or_else(|| Self::partial_start_entries(&index, pointer, bytes, owned))
                .or_else(|| Self::relative_access_entries(&index, selected_pointer, bytes, owned))
                .or_else(|| {
                    Self::entry_at_known_place(&index, selected_pointer, bytes, owned, assumptions)
                }) {
            entries
        } else if index.points_initialized
            && let Some(entry) = Self::entries_at_bounded_place(
                &index,
                selected_pointer,
                &selected_pointer.offset_by_bytes(bytes),
                owned,
                assumptions,
            )
            .and_then(|mut entries| entries.next())
        {
            covers = true;
            MemoryAccessEntries::SingleSupplier(Some(entry))
        } else if index.points_initialized
            && let Some(entry) = index.symbolic.one_sided_owner(
                selected_pointer,
                i128::from(bytes),
                &index.graph,
                &index.resources.facts,
                assumptions,
            )
        {
            covers = true;
            MemoryAccessEntries::SingleSupplier(Some(entry))
        } else {
            if !index.points_initialized {
                return None;
            }
            // A split suffix may be the unique owner beginning at the exact
            // query even when several pieces share its base. Do not use this
            // lookup for additive prefixes: they need not select that suffix.
            let starting_owner = owned
                .then(|| index.query.class(selected_pointer))
                .flatten()
                .and_then(|class| index.symbolic.sole_owned_start(class));
            let entry = starting_owner
                .or_else(|| {
                    index
                        .query
                        .sole_access_supplier(&index.symbolic, selected_pointer, owned)
                })
                .or_else(|| {
                    (!owned)
                        .then(|| {
                            index.query.sole_access_supplier(
                                &index.symbolic,
                                selected_pointer,
                                true,
                            )
                        })
                        .flatten()
                })
                .or_else(|| Self::sole_affine_supplier(&index, selected_pointer, owned))?;
            MemoryAccessEntries::SingleSupplier(Some(entry))
        };
        Some(
            MemoryAccessCandidates {
                entries,
                query: pointer.clone(),
                index,
                preferred_owner: None,
            }
            .prefer_owned_supplier(!owned && !covers, bytes),
        )
    }

    /// Owned whole-cell matches or complete affine interval candidates for
    /// writes. Read payloads are unsuitable: a matching view could hide an owner.
    /// Unknown support is refused before testing any candidate.
    #[cfg(test)]
    pub(super) fn concrete_write_entries(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
    ) -> Option<MemoryAccessCandidates> {
        self.concrete_access_entries(pointer, bytes, assumptions, true)
    }

    /// One write supplier from the shared trusted graph/index checkpoint.
    /// Beside views, a prepared, complete affine block with one memory owner
    /// needs no supplier search even when its bounds or access are symbolic.
    /// Ambiguity or unsupported equality reports unknown before checking; a
    /// selected owner's failed quantity or coverage check is final.
    pub(super) fn write_access(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
    ) -> Option<SelectedMemoryAccess> {
        self.access_entries(pointer, bytes, assumptions, true)?
            .select()
    }

    #[cfg(test)]
    fn concrete_access_entries(
        &self,
        pointer: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
        owned: bool,
    ) -> Option<MemoryAccessCandidates> {
        let index = self.memory_query(assumptions, pointer);
        let entries = Self::indexed_access_entries(&index, pointer, bytes, owned)?;
        Some(MemoryAccessCandidates {
            entries,
            query: pointer.clone(),
            index,
            preferred_owner: None,
        })
    }

    fn indexed_access_entries(
        index: &PairedMemoryIndex,
        pointer: &Address,
        bytes: u32,
        owned: bool,
    ) -> Option<MemoryAccessEntries> {
        let class = index.query.class(pointer)?;
        if index.points_initialized {
            let entries = index
                .points
                .classes
                .get(&class)
                .and_then(|bucket| if owned { &bucket.writes } else { &bucket.reads }.get(&bytes))
                .cloned()
                .unwrap_or_default();
            // A graph answer is equality or unknown, not disequality. Scalar
            // arithmetic and state transport can justify an access outside
            // this address closure, so an unbound class is unknown within
            // this fragment. A bound whole-cell class
            // supplies checked address evidence and needs no spelling search.
            // Writes select only positive concrete owners under the same
            // footprint/width eligibility rule; views never enter that payload.
            if !entries.is_empty() {
                return Some(MemoryAccessEntries::Exact(entries.owned_values()));
            }
        }
        // A raw structural root has not registered every occurrence's load
        // origin. Closing just the queried load cannot establish complete
        // supplier coverage, so a load query on it takes positive interval
        // hits only and never a decisive miss. Publication makes this
        // fragment complete; a simple lookup must never register the entire
        // input itself.
        let load_block = match &pointer.base {
            AddressBase::Load(_) | AddressBase::SliceData(_) => true,
            AddressBase::Symbolic(variable) => crate::kernel::is_load_variable(variable),
            _ => false,
        };
        let graph = &index.graph;
        let point = index.interval_point(pointer)?;
        let bucket = index.addresses.classes.get(&point.representative)?;
        let complete = (index.points_initialized
            || (!load_block && !graph.pointer_is_classed(&pointer.base)))
            && graph.affine_addresses_complete(&point.representative)
            && bucket.read_intervals.len() == bucket.memory_count;
        let start = point.offset.checked_add(&bucket.origin)?;
        let end = start.checked_add(&AffineOffset::constant(i128::from(bytes)))?;
        let intervals = if owned {
            &bucket.write_intervals
        } else {
            &bucket.read_intervals
        };
        let mut entries = intervals.covering(&AddressCoordinate(start), &AddressCoordinate(end));
        if !complete || !point.offset.is_constant() || !bucket.origin.is_constant() {
            // Retained interval hits are positive supplier evidence even if
            // this fragment is incomplete. Only a complete concrete interval
            // index can make an empty lexical result a decisive miss.
            point.offset.to_offset_term()?;
            bucket.origin.to_offset_term()?;
            let first = entries.next()?;
            return Some(MemoryAccessEntries::Prefixed(Some(first), entries));
        }
        Some(MemoryAccessEntries::Intervals(entries))
    }

    /// Retained footprint witnessing one C object. Object identity has its
    /// own typed key: raw address equality between adjacent objects is not
    /// provenance. Lookup never visits other members of an address/block class.
    pub(in crate::kernel) fn memory_object_evidence(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> Option<&ResourceFact> {
        let object = pointer.object_identity();
        if let Some(entry) = self.storage.index.memory_objects.supplier(&object) {
            crate::instrumentation::record_deterministic_work(1);
            return self.storage.facts.get(&entry);
        }
        // Exact structural evidence is available on raw explicit inputs. A
        // cold miss cannot have graph payloads and must not walk equality
        // history to discover that; publication belongs to its producer.
        self.memory_equalities
            .lock()
            .expect("memory equality index")
            .published
            .as_ref()?;
        let index = self.memory_query(assumptions, &object);
        let class = index.query.class(&object)?;
        let entry = index.symbolic.object_supplier(class)?;
        crate::instrumentation::record_deterministic_work(1);
        self.storage.facts.get(&entry)
    }

    /// Whether a held entry, owned or viewed, covers the byte at `pointer`,
    /// under any name for it. As for the object evidence above, a context whose
    /// producer has not published it is not registered by a lookup.
    pub(in crate::kernel) fn holds_byte_at(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        let equalities = self.memory_equalities.lock();
        let published = equalities
            .expect("memory equality index")
            .published
            .is_some();
        let byte = crate::kernel::AccessExtent::Bytes(1);
        published && self.holds_whole_access(pointer, byte, assumptions)
    }

    /// Select only suppliers at the explicit footprint, covering its start,
    /// or starting inside its concrete byte span. Symbolic ambiguity refuses;
    /// no base bucket, spelling enumeration, or ambient normalization is used.
    pub(super) fn memory_fact_candidates(
        &self,
        range: &MemoryRange,
        owned: bool,
        assumptions: &PureFactContext,
    ) -> MemoryFactCandidates {
        // The derived numeric union is confined to this selected query.
        // Coverage and ownership still check the live supplier before use.
        let graph = EqualityGraph::clone(&assumptions.equality_graph);
        if let Some(endpoint) = crate::kernel::memory_history::checked_pointer_read_stored_value(
            range.base(),
            assumptions,
        ) {
            graph.add_checked_read_equality(range.base(), &endpoint);
        }
        let index = self.memory_query_in_graph(
            if graph.input_key() == assumptions.equality_graph.input_key() {
                &assumptions.equality_graph
            } else {
                &graph
            },
            MemoryQuery::Footprint(range),
        );
        // A wide range is found by its footprint and addresses; it has no
        // 32-bit element coordinate.
        let bound_coordinates = (!range.has_wide_bounds())
            .then(|| memory_candidate_coordinate(range, range.start_operand()))
            .flatten();
        MemoryFactCandidates {
            entries: MemoryFactEntries {
                index: index.clone(),
                range: range.clone(),
                owned,
                assumptions: assumptions.clone(),
                bound_coordinates,
            },
            index,
        }
    }
}

fn address_at_wide_index(root: &Address, index: SharedMachineIntegerTerm, width: u32) -> Address {
    root.with_offset(AddressOffset::add(
        root.offset.clone(),
        crate::kernel::memory_history::rebuild_scaled_pointer_index(
            index,
            i64::from(width),
            Some(true),
        ),
    ))
}

/// Where a wide `(x + i)[s..e]` starts, as `x[i + s]`. `None` where its start
/// is already spelled with one index. A lookup key: coverage checks the sum.
fn joined_start(range: &MemoryRange) -> Option<Address> {
    let (start, _) = range.wide_bound_operands()?;
    if start.uint64_constant() == Some(0) {
        return None;
    }
    let (root, start, _) = super::resource_algebra::wide_normalization_form(range)?;
    (root != *range.base()).then(|| address_at_wide_index(&root, start, range.element_width()))
}

/// The constant interval a signed 32-bit stored bound lies in: its own
/// constant, else one indexed interval lookup.
fn int32_bound_interval(
    term: &StoredMachineTerm,
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    term.as_const()
        .map(|value| {
            let value = i64::from(value as i32);
            (value, value)
        })
        .or_else(|| assumptions.indexed_constant_interval_view(term.operand_view(), false))
}

fn direct_endpoint_separation(
    end: &StoredMachineTerm,
    start: &StoredMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    if end == start
        || assumptions.exact_written_condition_value(&StoredConditionTerm::word32_compare_views(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [end.operand_view(), start.operand_view()],
        )) == Some(true)
    {
        return true;
    }
    let interval = |term: &StoredMachineTerm| int32_bound_interval(term, assumptions);
    match (interval(end), interval(start)) {
        (Some((_, upper)), Some((lower, _))) => upper <= lower,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_order_bounds_select_memory_suppliers_without_export() {
        use crate::kernel::{
            IntegerTerm, KernelTerm, KernelTermExport, MachineIntegerType,
            SharedMachineIntegerTerm, test_terms as t,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let lower = t::int32_sum(t::int32_variable(991421), t::int32_variable(991422));
        let cursor = t::int32_variable(991423);
        let end = t::int32_variable(991424);
        let observe = |value: &KernelTerm| {
            IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, value.clone())
                    .unwrap(),
            )
        };
        for strict in [false, true] {
            let condition = if strict {
                crate::kernel::IntegerComparisonOperator::LessThan
                    .condition(observe(&lower), observe(&cursor))
            } else {
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(observe(&lower), observe(&cursor))
            };
            let facts = PureFactContext::new().assume_condition_field(condition, true);
            let base = Address::symbolic(Variable(991425));
            let start = if strict {
                t::int32_sum(lower.clone(), t::int32_literal(1))
            } else {
                lower.clone()
            };
            let owned = ResourceFact::own_memory(t::int32_range(base.clone(), start, end.clone()));
            let resources =
                ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owned.clone());
            resources.admit_memory_input(&facts);
            let query = t::int32_range(
                base,
                cursor.clone(),
                t::int32_sum(cursor.clone(), t::int32_literal(1)),
            );
            let exports = KernelTermExport::machine_export_count();
            let without_bound =
                resources.memory_fact_candidates(&query, true, &PureFactContext::new());
            assert!(
                !without_bound.entries.iter().any(|entry| without_bound
                    .index
                    .resources
                    .facts
                    .get(&entry)
                    == Some(&owned))
            );
            let candidates = resources.memory_fact_candidates(&query, true, &facts);
            assert!(
                candidates
                    .entries
                    .iter()
                    .any(|entry| candidates.index.resources.facts.get(&entry) == Some(&owned))
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn kept_field_uses_checked_constant_coordinates_and_full_width() {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::symbolic(Variable(989_810));
        let query = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::add(
                crate::kernel::test_terms::int32_var_offset(Variable(989_811), 4),
                crate::kernel::test_terms::int32_var_offset(Variable(989_812), 4),
            ),
        );
        let equality = Proposition::condition_is(
            StoredConditionTerm::address_equal(&query.clone(), &owner.offset_by_bytes(24)),
            true,
        );
        let assumptions = PureFactContext::new().assume_proposition(equality);
        let range = crate::kernel::test_terms::int32_literal_range(owner, 0, 8);
        let resources = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_fact(ResourceFact::own_memory(range));
        let kept = crate::kernel::primitives::CallKeptRanges::new(resources, vec![], None);
        assert!(kept.holds_access(&query, 8, &assumptions));
        assert!(!kept.holds_access(&query, 12, &assumptions));
        assert!(!kept.holds_access(&query, 8, &PureFactContext::new()));
    }

    #[test]
    fn wide_read_aligns_external_buffer_from_symbolic_cursor() {
        use crate::kernel::test_terms as roots;
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(989_100), 1),
        );
        let narrow = base.offset_by_elements(roots::view(&roots::int32_variable(989_101)), 1);
        let index = roots::uint64_var(Variable(989_102));
        let wide = base.offset_by_typed_elements(roots::view(&index), 1, true, true);
        let query = Address::symbolic(Variable(989_103));
        let aliases = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&query.clone(), &narrow.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&narrow, &wide.clone()),
                true,
            );
        let resources = ResourceContext::new_with_equalities(&aliases).unchecked_with_fact(
            ResourceFact::view_memory(crate::kernel::test_terms::wide_range(
                base.clone(),
                crate::kernel::test_terms::uint64_literal(0),
                crate::kernel::test_terms::uint64_literal(5552),
                1,
            )),
        );
        let facts = aliases.clone().assume_condition_field(
            roots::conditions::uint64_less_than(index.clone(), roots::uint64_literal(5552)),
            true,
        );
        let facts = facts.assume_condition_field(
            roots::conditions::uint64_less_than(
                roots::uint64_binary(
                    MachineBinaryOp::Add,
                    index.clone(),
                    roots::uint64_literal(1),
                ),
                roots::uint64_literal(5552),
            ),
            true,
        );
        let candidates = resources
            .read_access(&query, 1, &facts)
            .expect("buffer supplier remains indexed");
        assert!(
            candidates.source.index.graph.are_equal(&query, &wide),
            "cursor equality remains checked"
        );
        assert_eq!(
            candidates
                .source
                .index
                .graph
                .pointer_at_base_with_wide_index(&query, &base),
            Some(wide),
            "alignment keeps native index"
        );
        assert!(candidates.address().is_some(), "candidate address");
        assert!(resources.permits_memory_read(&query, 1, &facts));
        assert!(resources.permits_memory_read(&query.offset_by_bytes(1), 1, &facts));
        // The two proved byte bounds cover the full two-byte access.
        assert!(resources.permits_memory_read(&query, 2, &facts));
        assert!(!ResourceContext::new().permits_memory_read(&query, 1, &facts));
        let last_byte = aliases.clone().assume_condition_field(
            roots::conditions::uint64_equal(index.clone(), roots::uint64_literal(5551)),
            true,
        );
        assert!(resources.permits_memory_read(&query, 1, &last_byte));
        assert!(!resources.permits_memory_read(&query, 2, &last_byte));
        let boundary = aliases.assume_condition_field(
            roots::conditions::uint64_equal(index, roots::uint64_literal(5552)),
            true,
        );
        assert!(!resources.permits_memory_read(&query, 1, &boundary));
        assert!(!resources.permits_memory_read(&query.offset_by_bytes(1), 1, &boundary));
    }

    #[test]
    fn native_suffix_view_authorizes_its_first_byte() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::{
            MachineBinaryOp, MachineCastSpelling, MachineIntegerType, test_terms as t,
        };
        let base = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0))
            .offset_by_elements(t::view(&t::int32_variable(983_710)), 1);
        let whole = t::uint64_var(Variable(983_711));
        let remaining = t::uint64_var(Variable(983_712));
        let available = t::uint64_range(base.clone(), t::uint64_literal(0), whole.clone(), 1);
        let offset = t::uint64_binary(MachineBinaryOp::Subtract, whole.clone(), remaining.clone());
        let selected = base.offset_by_typed_elements(t::view(&offset), 1, true, true);
        let temporary = Address::symbolic(Variable(983_713));
        let required = ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(
            temporary.clone(),
            0,
            1,
            1,
        ));
        let bounded = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&temporary, &selected),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_less_equal(whole.clone(), t::uint64_literal(5551)),
                true,
            );
        let suffix = bounded.clone().assume_condition_field(
            t::root_condition::uint64_less_equal(remaining.clone(), whole.clone()),
            true,
        );
        let facts = suffix.clone().assume_condition_field(
            t::root_condition::uint64_less_equal(t::uint64_literal(1), remaining.clone()),
            true,
        );
        let held = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(ResourceFact::view_memory(available));
        assert!(
            held.satisfies_fact(&required, &facts),
            "a nonempty held suffix authorizes one byte"
        );
        assert!(held.permits_memory_read(required.memory_range().unwrap().base(), 1, &facts));
        assert!(
            !held.satisfies_fact(&required, &suffix),
            "an empty suffix must not authorize a read"
        );
        let low = |root| {
            t::machine_cast_spelled(
                MachineCastSpelling::UInt32From64,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int32,
                root,
            )
        };
        let low_word = bounded
            .assume_condition_field(
                t::root_condition::signed_less_equal(low(remaining.clone()), low(whole.clone())),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_less_equal(t::uint64_literal(1), remaining),
                true,
            );
        assert!(
            !held.satisfies_fact(&required, &low_word),
            "truncated bounds are not native coverage"
        );
        let only_viewable = facts.assume_proposition(Proposition::MemoryLoadable {
            point: Default::default(),
            memory: SymbolicMemory::new(),
            base,
            bytes: t::stored(whole),
            wide: true,
        });
        assert!(
            !ResourceContext::new().satisfies_fact(&required, &only_viewable),
            "range arithmetic cannot mint a view"
        );
    }

    // A partial resource frame leaves a constant-base range covering two
    // fields. A modeled pointer alias must still select an interior field.
    #[test]
    fn modeled_pointer_alias_selects_interior_of_constant_base_owner() {
        let _session = crate::kernel::VerificationSession::enter();
        let parent = Address::symbolic(Variable(4000000));
        let model = Address::symbolic(Variable(4065536));
        let old_read = parent.with_offset(crate::kernel::test_terms::int32_var_offset(
            Variable(1542185793994),
            4,
        ));
        let cursor = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(2035320285104), 4),
        );
        let parameter = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(100000), 4),
        );
        let facts = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&parameter.clone(), &parent),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&old_read.clone(), &model.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &old_read),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &model.clone()),
                true,
            );
        let range = |base: Address, start: u32, end: u32| {
            crate::kernel::test_terms::int32_literal_range(base, start, end)
        };
        let resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(ResourceFact::own_memory(range(parameter.clone(), 0, 2)))
            .unchecked_with_fact(ResourceFact::own_memory(range(parameter, 4, 6)))
            .unchecked_with_fact(ResourceFact::own_memory(range(model.clone(), 2, 6)))
            .unchecked_with_fact(ResourceFact::own_memory(range(model.clone(), 20, 24)))
            .unchecked_with_fact(ResourceFact::view_memory(range(model, 6, 8)));
        let required = ResourceFact::own_memory(range(cursor.clone(), 4, 6));
        let residual = resources
            .clone()
            .without_fact_incrementally(&required, &facts)
            .expect("the selected interior field is owned");
        assert!(residual.satisfies_fact(
            &ResourceFact::own_memory(range(cursor.clone(), 2, 4)),
            &facts
        ));
        assert!(!residual.satisfies_fact(&required, &facts));
        assert!(resources.permits_memory_read(&cursor.offset_by_bytes(16), 8, &facts));
        assert!(resources.permits_memory_read(&cursor.offset_by_bytes(24), 8, &facts));
        for (start, end) in [(0, 2), (4, 7), (6, 8)] {
            let unowned = ResourceFact::own_memory(range(cursor.clone(), start, end));
            assert!(
                resources
                    .clone()
                    .without_fact_incrementally(&unowned, &facts)
                    .is_none()
            );
        }
        assert!(
            resources
                .without_fact_incrementally(&required, &PureFactContext::new())
                .is_none()
        );
    }

    #[test]
    fn modeled_pointer_alias_selects_one_of_multiple_owned_fields() {
        let _session = crate::kernel::VerificationSession::enter();
        let parent = Address::symbolic(Variable(4000000));
        let model = Address::symbolic(Variable(4065536));
        let old_read = parent.with_offset(crate::kernel::test_terms::int32_var_offset(
            Variable(1542185793994),
            4,
        ));
        let cursor = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(2035320285104), 4),
        );
        let parameter = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(100000), 4),
        );
        let facts = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&parameter, &parent),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&old_read.clone(), &model.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &old_read.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &model),
                true,
            );
        let owner = |offset| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                old_read.offset_by_bytes(offset),
                0,
                1,
                8,
            ))
        };
        let resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(owner(8))
            .unchecked_with_fact(owner(0));
        assert!(
            facts
                .equality_graph
                .are_equal(&cursor.offset_by_bytes(8), &old_read.offset_by_bytes(8))
        );
        assert!(resources.permits_memory_read(&cursor.offset_by_bytes(8), 8, &facts));
        assert!(
            !facts
                .equality_graph
                .are_equal(&cursor.offset_by_bytes(8), &old_read.offset_by_bytes(16))
        );
        assert!(!resources.permits_memory_read(&cursor.offset_by_bytes(8), 9, &facts));
        assert!(!resources.permits_memory_read(&cursor.offset_by_bytes(16), 8, &facts));
        let missing_alias = PureFactContext::new();
        assert!(!resources.permits_memory_read(&cursor.offset_by_bytes(8), 8, &missing_alias));
    }

    fn view(base: &Address, start: u32, end: u32) -> ResourceFact {
        ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(
            base.clone(),
            start,
            end,
            1,
        ))
    }

    #[test]
    fn registrations_follow_merges_before_payloads_are_filed() {
        use crate::kernel::test_terms as t;
        let graph = PureFactContext::new().equality_graph.clone();
        let base = Address::symbolic(Variable(983_000));
        let other = Address::symbolic(Variable(983_001));
        let range = |address: &Address| {
            t::int32_width_range(address.clone(), 0u32, t::int32_variable(983_002), 1)
        };
        let first = ResourceFact::view_memory(range(&base));
        let second = ResourceFact::view_memory(range(&other));
        let mut inputs = [
            EntryUpdate::new(1, true, &first),
            EntryUpdate::new(2, true, &second),
        ];
        let mut symbolic = symbolic::RangeSupports::default();
        let mut points = AddressPoints::default();
        let mut shapes = shape_points::ShapePoints::default();
        for update in &mut inputs {
            update.register(&graph, &mut symbolic);
        }
        graph.add_checked_read_equality(&base, &other);
        graph.add_checked_read_equality(&range(&base).end_pointer(), &range(&other).end_pointer());
        for update in inputs {
            update.apply(&graph, &mut points, &mut shapes, &mut symbolic);
        }
        let class = graph.address_class(graph.register_address(&base));
        assert_eq!(points.classes.get(&class).unwrap().entries.len(), 2);
        let footprint = graph.register_range_footprint(&range(&base));
        assert_eq!(
            symbolic.footprint_entries(footprint, false).unwrap().len(),
            2
        );
    }

    #[test]
    fn concrete_read_coverage_tracks_resource_deltas_and_isolates_forks() {
        let base = Address::symbolic(Variable(851_000));
        let alias = Address::symbolic(Variable(851_001));
        let empty = PureFactContext::new();
        let resources =
            ResourceContext::new_with_equalities(&empty).unchecked_with_fact(view(&base, 0, 8));
        let facts = empty.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        );
        assert!(resources.permits_memory_read(&alias, 8, &facts));
        assert!(!resources.permits_memory_read(&alias, 9, &facts));
        assert!(!resources.permits_memory_read(&alias, 1, &empty));
        let short = view(&base, 2, 4);
        let mixed = resources.clone().unchecked_with_fact(short.clone());
        assert!(mixed.concrete_read_entries(&base, 8, &facts).is_some());
        // A shorter nearest predecessor must not hide the longer view.
        let interior = base.with_offset(AddressOffset::constant(4));
        assert!(mixed.permits_memory_read(&interior, 4, &facts));
        let restored = mixed.clone().without_exact_representation(&short).unwrap();
        assert!(restored.concrete_read_entries(&alias, 8, &facts).is_some());
        assert!(resources.concrete_read_entries(&alias, 8, &facts).is_some());
        assert!(mixed.concrete_read_entries(&alias, 8, &facts).is_some());
        assert!(restored.memory_write_range(&alias, 1, &facts).is_none());
    }

    #[test]
    fn overlapping_views_use_complete_read_intervals() {
        let base = Address::symbolic(Variable(851_010));
        let facts = PureFactContext::new();
        let resources = ResourceContext::new()
            .unchecked_with_fact(view(&base, 0, 8))
            .unchecked_with_fact(view(&base, 4, 12));
        let at = |offset| base.with_offset(AddressOffset::constant(offset));
        assert!(resources.concrete_read_entries(&at(6), 6, &facts).is_some());
        assert!(resources.permits_memory_read(&at(6), 6, &facts));
        assert!(!resources.permits_memory_read(&at(6), 7, &facts));
        assert!(!resources.permits_memory_read(&at(12), 1, &facts));
    }

    #[test]
    fn write_intervals_preserve_authority_coverage_and_branch_isolation() {
        let base = Address::symbolic(Variable(861_000));
        let middle = Address::symbolic(Variable(861_001));
        let alias = Address::symbolic(Variable(861_002));
        let owned_range = crate::kernel::test_terms::int32_width_range(base.clone(), 0, 32, 1);
        let owned = ResourceFact::own_memory(owned_range.clone());
        // An exact-size view must neither grant writes nor hide a longer owner.
        let short = view(&base, 8, 12);
        let empty = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&empty)
            .unchecked_with_fact(owned.clone())
            .unchecked_with_fact(short.clone());
        let sibling = resources.clone();
        let displaced = base.with_offset(AddressOffset::constant(8));
        let facts = empty
            .clone()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&displaced, &middle.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&middle, &alias.clone()),
                true,
            );
        assert!(
            resources
                .concrete_write_entries(&alias, 4, &facts)
                .is_some()
        );
        assert_eq!(
            resources.memory_write_range(&alias, 4, &facts),
            Some(&owned_range)
        );
        assert_eq!(
            resources.memory_write_range(&alias, 24, &facts),
            Some(&owned_range)
        );
        assert!(resources.memory_write_range(&alias, 25, &facts).is_none());
        assert!(sibling.memory_write_range(&alias, 4, &empty).is_none());
        let views = resources
            .clone()
            .without_exact_representation(&owned)
            .unwrap();
        assert!(views.permits_memory_read(&alias, 4, &facts));
        assert!(views.memory_write_range(&alias, 4, &facts).is_none());
        let restored = views.unchecked_with_fact(owned);
        assert_eq!(
            restored.memory_write_range(&alias, 24, &facts),
            Some(&owned_range)
        );
    }

    #[test]
    fn permission_requires_all_bytes_of_a_pointer_sized_access() {
        let base = Address::symbolic(Variable(851_015));
        let facts = PureFactContext::new();
        let slot = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 1),
        ));
        assert!(slot.permits_memory_read(&base, 4, &facts));
        assert!(!slot.permits_memory_read(&base, C_POINTER_BYTE_WIDTH, &facts));
        assert!(
            slot.memory_write_range(&base, C_POINTER_BYTE_WIDTH, &facts)
                .is_none()
        );
        // A pointer occupies one pointer cell or two adjacent int32 cells.
        for width in [4, C_POINTER_BYTE_WIDTH] {
            let range = MemoryRange::new_with_element_width(
                base.clone(),
                &crate::kernel::test_terms::int32_literal(0u32),
                &crate::kernel::test_terms::int32_literal(C_POINTER_BYTE_WIDTH / width),
                width,
            );
            let cells = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range));
            assert!(cells.permits_memory_read(&base, C_POINTER_BYTE_WIDTH, &facts));
            assert!(
                cells
                    .memory_write_range(&base, C_POINTER_BYTE_WIDTH, &facts)
                    .is_some()
            );
            assert!(!cells.permits_memory_read(
                &base.offset_by_bytes(4),
                C_POINTER_BYTE_WIDTH,
                &facts
            ));
            assert!(
                cells
                    .memory_write_range(&base.offset_by_bytes(4), C_POINTER_BYTE_WIDTH, &facts)
                    .is_none()
            );
        }
        let bytes = ResourceContext::new().unchecked_with_fact(view(&base, 0, 4));
        assert!(!bytes.permits_memory_read(&base, C_POINTER_BYTE_WIDTH, &facts));
        let byte_owner = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(base.clone(), 0, 4, 1),
        ));
        assert!(
            byte_owner
                .memory_write_range(&base, C_POINTER_BYTE_WIDTH, &facts)
                .is_none()
        );
    }

    #[test]
    fn mixed_span_reads_find_covering_view_hidden_by_shorter_predecessor() {
        let base = Address::symbolic(Variable(851_020));
        let alias = Address::symbolic(Variable(851_021));
        let empty = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&empty)
            .unchecked_with_fact(view(&base, 0, 32))
            .unchecked_with_fact(view(&base, 4, 8));
        let middle = Address::symbolic(Variable(851_022));
        let displaced = base.with_offset(AddressOffset::constant(8));
        let facts = empty
            .assume_condition_field(
                StoredConditionTerm::address_equal(&displaced, &middle.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&middle, &alias.clone()),
                true,
            );
        let interior = alias.with_offset(AddressOffset::constant(4));
        assert!(
            resources
                .concrete_read_entries(&interior, 20, &facts)
                .is_some()
        );
        assert!(resources.permits_memory_read(&interior, 20, &facts));
        assert!(!resources.permits_memory_read(&interior, 21, &facts));
        let without_long = resources
            .clone()
            .without_exact_representation(&view(&base, 0, 32))
            .unwrap();
        assert!(!without_long.permits_memory_read(&interior, 1, &facts));
        assert!(resources.permits_memory_read(&interior, 20, &facts));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/primitives/memory_equality_index/tests.rs");
    }
}
