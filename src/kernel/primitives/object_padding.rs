//! Bytes of an object that belong to none of its fields.
//!
//! `views *s` promises initialized fields and says nothing about the padding
//! between them, which no caller need have written. A clause over padded
//! objects leaves one record: where its objects start, how far apart they are,
//! and the gaps within each. An access is placed against the gaps by its
//! offset modulo the stride, so `s[i].x` clears them wherever `i` lands, and an
//! array of any length costs one record.
//!
//! The record is separate from [`HeapMemory::uninitialized_objects`], whose
//! presence makes every store and typed run track initialization. Padding asks
//! nothing of an access that keeps to the fields.

use super::*;
use crate::kernel::reasoning::memory_resolution::offset_atoms_and_constant;

/// The gaps of one object, repeated every `stride` bytes.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ObjectPadding {
    stride: u32,
    /// Offset and length of each gap: nonempty, ascending, disjoint, and
    /// inside `0..stride`.
    gaps: Arc<[(u32, u32)]>,
}

impl ObjectPadding {
    /// The gaps `runs`, the bytes that hold values, leave in `stride` bytes.
    /// `None` when they leave none.
    pub fn outside_runs(stride: u32, runs: impl IntoIterator<Item = (u32, u32)>) -> Option<Self> {
        let mut runs = runs.into_iter().collect::<Vec<_>>();
        runs.sort_unstable();
        runs.push((stride, 0));
        let mut gaps = Vec::new();
        let mut covered = 0;
        for (start, length) in runs {
            let start = start.min(stride);
            if start > covered {
                gaps.push((covered, start - covered));
            }
            covered = covered.max(start.saturating_add(length));
        }
        (!gaps.is_empty()).then(|| Self {
            stride,
            gaps: gaps.into(),
        })
    }

    /// The number of objects in `range`, when its length is a constant.
    pub(in crate::kernel) fn count_in(&self, range: &MemoryRange) -> Option<u32> {
        range
            .constant_byte_count()
            .map(|bytes| bytes.div_ceil(self.stride))
    }

    /// Whether an access of `width` bytes, starting `low..=high` bytes into
    /// an object or a whole number of objects from there, may take a gap byte.
    fn meets(&self, low: i64, high: i64, width: u32) -> bool {
        let stride = i64::from(self.stride);
        let Some(length) = high
            .checked_sub(low)
            .and_then(|span| span.checked_add(i64::from(width)))
        else {
            return true;
        };
        if length >= stride {
            return true;
        }
        let start = low.rem_euclid(stride);
        let end = start + length;
        self.gaps.iter().any(|&(gap, bytes)| {
            crate::instrumentation::record_deterministic_work(1);
            let (gap, gap_end) = (i64::from(gap), i64::from(gap) + i64::from(bytes));
            // An access may run into the next object.
            (gap < end && start < gap_end) || gap + stride < end
        })
    }
}

/// The padding of the objects one clause names.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) struct PaddedObjects {
    pub(in crate::kernel) start: Address,
    /// `None` when only the clause's facts know the number.
    count: Option<u32>,
    padding: ObjectPadding,
    /// Intervals of bytes from `start` written since the clause was opened:
    /// ascending, disjoint and non-adjacent. Only writes that meet a gap at a
    /// constant offset are here.
    written: Arc<[(i64, i64)]>,
}

impl PaddedObjects {
    /// The offsets from `start` an access at `pointer` may begin at, up to
    /// whole objects. `None` is anywhere.
    fn placed(
        &self,
        pointer: &Address,
        assumptions: Option<&PureFactContext>,
    ) -> Option<(i64, i64)> {
        let displacement = pointer.offset_from_base(&self.start)?;
        let (atoms, constant) = offset_atoms_and_constant(&displacement);
        let stride = i64::from(self.padding.stride);
        let mut placed = (constant, constant);
        for atom in &atoms {
            crate::instrumentation::record_deterministic_work(1);
            let scale = match atom.view() {
                OffsetView::Int32Scaled { byte_width, .. }
                | OffsetView::Int64Scaled { byte_width, .. } => byte_width,
                _ => return None,
            };
            if scale % stride == 0 {
                continue;
            }
            let (low, high) = super::memory_state::scaled_index_bounds(atom, assumptions?)?;
            placed = (placed.0.checked_add(low)?, placed.1.checked_add(high)?);
        }
        Some(placed)
    }

    /// The constant offset from `start` of an access inside these objects.
    fn constant_offset(&self, pointer: &Address) -> Option<i64> {
        pointer.offset_from_base(&self.start)?.as_const()
    }

    /// Whether one gap holds all `width` bytes at `pointer`.
    fn has_gap_over(&self, pointer: &Address, width: u32) -> bool {
        let Some(offset) = self.constant_offset(pointer) else {
            return false;
        };
        let at = offset.rem_euclid(i64::from(self.padding.stride));
        !self.misses_the_objects(offset, width)
            && self.padding.gaps.iter().any(|&(gap, length)| {
                i64::from(gap) <= at && at + i64::from(width) <= i64::from(gap) + i64::from(length)
            })
    }

    fn misses_the_objects(&self, offset: i64, width: u32) -> bool {
        offset.saturating_add(i64::from(width)) <= 0
            || self
                .count
                .is_some_and(|count| offset >= i64::from(count) * i64::from(self.padding.stride))
    }

    fn may_hold_unwritten(
        &self,
        pointer: &Address,
        width: u32,
        assumptions: Option<&PureFactContext>,
    ) -> bool {
        if let Some(offset) = self.constant_offset(pointer) {
            return !self.misses_the_objects(offset, width)
                && self.padding.meets(offset, offset, width)
                && !self.covers(offset, width);
        }
        self.placed(pointer, assumptions)
            .is_none_or(|(low, high)| self.padding.meets(low, high, width))
    }

    /// Whether every gap byte of `offset..offset + width` was written. The
    /// written intervals also hold field bytes, so an access across both is
    /// asked about its gaps alone.
    fn covers(&self, offset: i64, width: u32) -> bool {
        self.gaps_in(offset, width)
            .is_some_and(|mut gaps| gaps.all(|(start, end)| self.written_over(start, end)))
    }

    fn written_over(&self, start: i64, end: i64) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        let at = self.written.partition_point(|&(_, stop)| stop < end);
        self.written.get(at).is_some_and(|&(from, _)| from <= start)
    }

    /// The parts of `offset..offset + width` that are gaps, clipped to it.
    /// `None` when there are too many objects to visit.
    fn gaps_in(&self, offset: i64, width: u32) -> Option<impl Iterator<Item = (i64, i64)> + '_> {
        const OBJECT_LIMIT: i64 = 4096;
        let stride = i64::from(self.padding.stride);
        let end = offset.checked_add(i64::from(width))?;
        let first = offset.div_euclid(stride).max(0);
        let last = self
            .count
            .map_or(i64::MAX, i64::from)
            .min(end.div_euclid(stride).checked_add(1)?);
        if last - first > OBJECT_LIMIT {
            return None;
        }
        Some((first..last).flat_map(move |object| {
            self.padding.gaps.iter().filter_map(move |&(gap, bytes)| {
                let start = object * stride + i64::from(gap);
                let (from, to) = (start.max(offset), (start + i64::from(bytes)).min(end));
                (from < to).then_some((from, to))
            })
        }))
    }

    fn write(&mut self, offset: i64, width: u32) {
        let (mut start, mut end) = (offset, offset + i64::from(width));
        let first = self.written.partition_point(|&(_, stop)| stop < start);
        let last = self.written.partition_point(|&(from, _)| from <= end);
        crate::instrumentation::record_deterministic_work(self.written.len() + 1);
        for &(from, stop) in &self.written[first..last] {
            start = start.min(from);
            end = end.max(stop);
        }
        let mut written = self.written[..first].to_vec();
        written.push((start, end));
        written.extend_from_slice(&self.written[last..]);
        self.written = written.into();
    }

    fn unwrite(&mut self, start: i64, end: i64) {
        crate::instrumentation::record_deterministic_work(self.written.len() + 1);
        self.written = self
            .written
            .iter()
            .flat_map(|&(from, to)| [(from, to.min(start)), (from.max(end), to)])
            .filter(|(from, to)| from < to)
            .collect();
    }

    /// The same objects, whatever has been written to them.
    fn names_the_objects_of(&self, other: &Self) -> bool {
        self.start == other.start && self.count == other.count && self.padding == other.padding
    }
}

/// Every padded object the memory's clauses name, by the pointer each start
/// was computed from.
pub(in crate::kernel) type PaddedObjectMap = HashedOrdMap<Address, Arc<[PaddedObjects]>>;

/// Where each recorded run of objects starts. Its key's variables are among
/// its own.
pub(in crate::kernel) fn padded_starts(
    objects: &PaddedObjectMap,
) -> impl Iterator<Item = &Address> {
    objects
        .iter()
        .flat_map(|(_, held)| held.iter().map(|objects| &objects.start))
}

/// The starts under each pointer whose objects `after` holds differently from
/// `before`.
pub(in crate::kernel) fn padded_starts_entering<'a>(
    before: &'a PaddedObjectMap,
    after: &'a PaddedObjectMap,
) -> impl Iterator<Item = &'a Address> + 'a {
    before
        .diff(after)
        .filter_map(|change| {
            crate::instrumentation::record_deterministic_work(1);
            after.get(change.key())
        })
        .flat_map(|held| held.iter().map(|objects| &objects.start))
}

/// The records with every pointer rewritten.
pub(in crate::kernel) fn map_padded_objects(
    objects: &PaddedObjectMap,
    mut pointer: impl FnMut(&Address) -> Address,
) -> PaddedObjectMap {
    let mut mapped = PaddedObjectMap::default();
    for held in objects.iter().flat_map(|(_, held)| held.iter()) {
        let start = pointer(&held.start);
        let key = start.object_base();
        let mut entries = mapped
            .get(&key)
            .map_or_else(Vec::new, |entries| entries.to_vec());
        entries.push(PaddedObjects {
            start,
            ..held.clone()
        });
        mapped.insert(key, entries.into());
    }
    mapped
}

/// What either arm of a join may leave unwritten: the objects of both, each
/// with only the writes every arm that names it made.
pub(in crate::kernel) fn join_padded_objects<'a>(
    first: &PaddedObjectMap,
    others: impl Iterator<Item = &'a PaddedObjectMap>,
) -> PaddedObjectMap {
    let mut joined = first.clone();
    for other in others {
        for change in first.diff(other) {
            crate::instrumentation::record_deterministic_work(1);
            let key = change.key();
            let Some(added) = other.get(key) else {
                continue;
            };
            let mut objects = joined
                .get(key)
                .map_or_else(Vec::new, |objects| objects.to_vec());
            for object in added.iter() {
                match objects
                    .iter_mut()
                    .find(|held| held.names_the_objects_of(object))
                {
                    Some(held) if held.written != object.written => {
                        held.written = intersection(&held.written, &object.written);
                    }
                    Some(_) => {}
                    None => objects.push(object.clone()),
                }
            }
            joined.insert(key.clone(), objects.into());
        }
    }
    joined
}

fn intersection(left: &[(i64, i64)], right: &[(i64, i64)]) -> Arc<[(i64, i64)]> {
    let (mut i, mut j) = (0, 0);
    let mut common = Vec::new();
    while let (Some(&(a, b)), Some(&(c, d))) = (left.get(i), right.get(j)) {
        crate::instrumentation::record_deterministic_work(1);
        if a.max(c) < b.min(d) {
            common.push((a.max(c), b.min(d)));
        }
        if b < d {
            i += 1;
        } else {
            j += 1;
        }
    }
    common.into()
}

impl ExecutionState {
    /// Opens clauses over padded objects a rewrite exposes here. No program
    /// memory changes, so the state stays at its point.
    pub(in crate::kernel) fn opening_object_padding(
        &self,
        objects: impl IntoIterator<Item = (Address, Option<u32>, ObjectPadding)>,
    ) -> Self {
        let mut memory = self.memory().clone();
        let mut changed = false;
        for (start, count, padding) in objects {
            changed = true;
            memory = memory.with_object_padding(&start, count, &padding);
        }
        if !changed {
            return self.clone();
        }
        self.viewing_memory_at_point(memory)
    }
}

impl SymbolicMemory {
    /// [`Self::with_object_padding`] for the objects a clause's range covers.
    pub fn with_range_padding(self, range: &MemoryRange, padding: &ObjectPadding) -> Self {
        let count = padding.count_in(range);
        self.with_object_padding(&range.start_pointer(), count, padding)
    }

    /// Opens a clause over `count` padded objects at `start`: it says nothing
    /// about their padding, so whatever was written there before no longer
    /// counts. A local's record already starts unwritten, and only loses what
    /// was written since.
    ///
    /// No byte changes, so a read here is the read it was before.
    pub fn with_object_padding(
        mut self,
        start: &Address,
        count: Option<u32>,
        padding: &ObjectPadding,
    ) -> Self {
        let base = intern_derivation_base(&mut self);
        if self.open_padding(start, count, padding) {
            record_memory_derivation(&mut self, MemoryDerivation::CellObserved { base });
        }
        self
    }

    /// [`Self::with_object_padding`] inside a transition that records its own
    /// derivation. Whether anything changed.
    pub(super) fn open_padding(
        &mut self,
        start: &Address,
        count: Option<u32>,
        padding: &ObjectPadding,
    ) -> bool {
        let objects = PaddedObjects {
            start: start.clone(),
            count,
            padding: padding.clone(),
            written: Arc::from([]),
        };
        let mut changed = false;
        if let Some(offset) = start.offset.as_const() {
            let end = count.map_or(i64::MAX, |count| {
                offset.saturating_add(i64::from(count) * i64::from(padding.stride))
            });
            let stale = self
                .heap
                .initialized
                .runs_meeting(start, offset, end)
                .filter_map(|(from, to)| {
                    let width = u32::try_from(to - from).ok()?;
                    Some(objects.gaps_in(from - offset, width).map_or_else(
                        || vec![(from, width)],
                        |gaps| {
                            gaps.map(|(from, to)| (offset + from, (to - from) as u32))
                                .collect()
                        },
                    ))
                })
                .flatten()
                .collect::<Vec<_>>();
            if !stale.is_empty() {
                changed = true;
                let record = &mut Arc::make_mut(&mut self.heap).initialized;
                for (at, width) in stale {
                    record.forget(&start.with_offset(AddressOffset::constant(at)), width);
                }
            }
        }
        if start.base.is_local_block() {
            return changed;
        }
        let key = start.object_base();
        let held = self.heap.padded_objects.get(&key);
        if held.is_some_and(|held| held.contains(&objects)) {
            return changed;
        }
        let mut entries = held.map_or_else(Vec::new, |held| held.to_vec());
        entries.retain(|held| !held.names_the_objects_of(&objects));
        entries.push(objects);
        Arc::make_mut(&mut self.heap)
            .padded_objects
            .insert(key, entries.into());
        true
    }

    pub(in crate::kernel) fn has_padded_objects(&self) -> bool {
        !self.heap.padded_objects.is_empty()
    }

    /// Whether an access of `width` bytes at `pointer`, as spelled, may take a
    /// padding byte nothing has written.
    pub(in crate::kernel) fn may_meet_unwritten_padding(
        &self,
        pointer: &Address,
        width: u32,
        assumptions: Option<&PureFactContext>,
    ) -> bool {
        !self.heap.padded_objects.is_empty()
            && self
                .heap
                .padded_objects
                .get(&pointer.object_base())
                .is_some_and(|objects| {
                    objects
                        .iter()
                        .any(|objects| objects.may_hold_unwritten(pointer, width, assumptions))
                })
    }

    /// Whether objects laid out as `padding` from `start` on lie on the padded
    /// objects this memory names there, gap over gap.
    pub(in crate::kernel) fn padding_lines_up(
        &self,
        start: &Address,
        padding: &ObjectPadding,
    ) -> bool {
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_none_or(|held| {
                held.iter().all(|objects| {
                    objects.padding == *padding
                        && objects
                            .placed(start, None)
                            .is_some_and(|(low, _)| low % i64::from(padding.stride) == 0)
                })
            })
    }

    /// The unwritten padding in the `bytes` bytes at `start`, as offsets from
    /// it. `None` when it cannot be listed.
    pub(in crate::kernel) fn unwritten_padding_in(
        &self,
        start: &Address,
        bytes: u32,
    ) -> Option<Vec<(u32, u32)>> {
        let mut found = Vec::new();
        for objects in self
            .heap
            .padded_objects
            .get(&start.object_base())
            .into_iter()
            .flat_map(|objects| objects.iter())
        {
            if !objects.may_hold_unwritten(start, bytes, None) {
                continue;
            }
            let offset = objects.constant_offset(start)?;
            for (from, to) in objects.gaps_in(offset, bytes)? {
                if !objects.written_over(from, to) {
                    found.push((
                        u32::try_from(from - offset).ok()?,
                        u32::try_from(to - from).ok()?,
                    ));
                }
            }
        }
        Some(found)
    }

    /// Records a store of `width` bytes at `pointer`. Only one that meets a
    /// gap at a constant offset changes anything.
    pub(in crate::kernel) fn write_padding(&mut self, pointer: &Address, width: u32) {
        if self.heap.padded_objects.is_empty() || width == 0 {
            return;
        }
        let key = pointer.object_base();
        let Some(held) = self.heap.padded_objects.get(&key) else {
            return;
        };
        let meets = |objects: &PaddedObjects| {
            objects
                .constant_offset(pointer)
                .filter(|_| objects.may_hold_unwritten(pointer, width, None))
        };
        if held.iter().all(|objects| meets(objects).is_none()) {
            return;
        }
        let mut entries = held.to_vec();
        for objects in &mut entries {
            if let Some(offset) = meets(objects) {
                objects.write(offset, width);
            }
        }
        Arc::make_mut(&mut self.heap)
            .padded_objects
            .insert(key, entries.into());
    }

    /// Whether the `bytes` bytes at `start` may be left unwritten: a local or
    /// heap block records it, and a clause's object allows it in its padding.
    pub(in crate::kernel) fn may_leave_unwritten(&self, start: &Address, bytes: u32) -> bool {
        if start.base.is_local_block() || matches!(start.base, AddressBase::Heap(_)) {
            return start.offset.as_const().is_some();
        }
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_some_and(|held| {
                held.iter()
                    .any(|objects| objects.has_gap_over(start, bytes))
            })
    }

    /// A copy left the `bytes` bytes at `start` unwritten, where
    /// [`Self::may_leave_unwritten`] allows it.
    pub(super) fn forget_written_padding(&mut self, start: &Address, bytes: u32) {
        self.forget_initialized_bytes(start, bytes);
        let key = start.object_base();
        if let Some(held) = self.heap.padded_objects.get(&key) {
            let mut entries = held.to_vec();
            for objects in &mut entries {
                if let Some(offset) = objects.constant_offset(start) {
                    objects.unwrite(offset, offset + i64::from(bytes));
                }
            }
            Arc::make_mut(&mut self.heap)
                .padded_objects
                .insert(key, entries.into());
        }
        if matches!(start.base, AddressBase::Heap(_)) {
            self.record_raw_write(start, bytes);
        }
    }

    /// The one gap layout of the padded objects `pointer` lies in.
    pub(in crate::kernel) fn padding_at(&self, pointer: &Address) -> Option<&ObjectPadding> {
        let held = self.heap.padded_objects.get(&pointer.object_base())?;
        let first = &held.first()?.padding;
        held.iter()
            .all(|objects| objects.padding == *first)
            .then_some(first)
    }

    /// Whether the memory names padded objects from `pointer`'s base.
    pub(in crate::kernel) fn names_padded_objects(&self, pointer: &Address) -> bool {
        !self.heap.padded_objects.is_empty()
            && self
                .heap
                .padded_objects
                .contains_key(&pointer.object_base())
    }

    /// The starts [`padded_starts_entering`] gives from `base` to this memory.
    pub(in crate::kernel) fn padded_starts_entering<'a>(
        &'a self,
        base: &'a Self,
    ) -> impl Iterator<Item = &'a Address> + 'a {
        padded_starts_entering(&base.heap.padded_objects, &self.heap.padded_objects)
    }

    /// Whether every padding byte `earlier` records as written still is.
    pub(in crate::kernel) fn keeps_written_padding_of(&self, earlier: &Self) -> bool {
        let (before, after) = (&earlier.heap.padded_objects, &self.heap.padded_objects);
        before.diff(after).all(|change| {
            crate::instrumentation::record_deterministic_work(1);
            let Some(objects) = before.get(change.key()) else {
                return true;
            };
            objects.iter().all(|earlier| {
                after
                    .get(change.key())
                    .into_iter()
                    .flat_map(|objects| objects.iter())
                    .filter(|later| later.names_the_objects_of(earlier))
                    .all(|later| {
                        earlier
                            .written
                            .iter()
                            .all(|&(start, end)| later.written_over(start, end))
                    })
            })
        })
    }
}

#[cfg(test)]
#[path = "object_padding_tests.rs"]
mod tests;
