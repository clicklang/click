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

    /// `gaps`, in order, in `stride` bytes. `None` when there are none.
    pub(in crate::kernel) fn of_gaps(stride: u32, gaps: Vec<(u32, u32)>) -> Option<Self> {
        (!gaps.is_empty()).then(|| Self {
            stride,
            gaps: gaps.into(),
        })
    }

    /// Whether one gap holds all `width` bytes at `offset`.
    fn covers_in_one_gap(&self, offset: i64, width: i64) -> bool {
        let at = offset.rem_euclid(i64::from(self.stride));
        self.gaps.iter().any(|&(gap, bytes)| {
            crate::instrumentation::record_deterministic_work(1);
            i64::from(gap) <= at && at + width <= i64::from(gap) + i64::from(bytes)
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
            && self.some_step(pointer, |at| self.padding.meets(at, at, width))
    }

    /// Whether `test` holds at some offset within one object that the shape of
    /// the indexes allows. True when they are too many to try.
    fn some_step(&self, pointer: &Address, mut test: impl FnMut(i64) -> bool) -> bool {
        let stride = i64::from(self.padding.stride);
        let Some((constant, step)) = self.steps_to(pointer) else {
            return true;
        };
        stride / step > STEP_LIMIT || (0..stride / step).any(|index| test(constant + index * step))
    }

    /// The offset of `pointer` from an object's start, up to whole objects, as
    /// a constant and a number of steps. Both may be at an index.
    fn steps_to(&self, pointer: &Address) -> Option<(i64, i64)> {
        let stride = i64::from(self.padding.stride);
        let root = self.start.object_base();
        let from_root = |address: &Address, stride| {
            let (atoms, constant) = offset_atoms_and_constant(&address.offset_from_base(&root)?);
            let (moved, step) = steps_by(&atoms, stride)?;
            Some((constant.checked_add(moved)?, step))
        };
        if let Some(offset) = pointer.offset_from_base(&self.start) {
            let (atoms, constant) = offset_atoms_and_constant(&offset);
            let (moved, step) = steps_by(&atoms, stride)?;
            return Some((constant.checked_add(moved)?, step));
        }
        let (start, step) = from_root(&self.start, stride)?;
        let (constant, step) = from_root(pointer, step)?;
        Some((constant.checked_sub(start)?, step))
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

    /// The initialized bytes recorded in the block of a local that these
    /// objects' gaps may cover, and the ones they do cover elsewhere. Objects
    /// at an index the facts do not settle may be any elements of the block.
    fn initialized_over_gaps(&self, initialized: &InitializedBytes) -> Vec<(Address, u32)> {
        let start = &self.start;
        let stride = i64::from(self.padding.stride);
        let at = |offset| start.with_offset(AddressOffset::constant(offset));
        let mut stale = Vec::new();
        let anchored = match start.offset.as_const() {
            Some(offset) => {
                let end = self.count.map_or(i64::MAX, |count| {
                    offset.saturating_add(i64::from(count) * stride)
                });
                Some((offset, offset, end, self.count))
            }
            None if start.base.is_local_block() => {
                let (atoms, constant) = offset_atoms_and_constant(&start.offset);
                // Before the block, so that every element of it is counted.
                steps_by(&atoms, stride)
                    .filter(|&(_, step)| step == stride)
                    .and_then(|(moved, _)| constant.checked_add(moved))
                    .map(|constant| (constant.rem_euclid(stride) - stride, 0, i64::MAX, None))
            }
            None => return stale,
        };
        if let Some((anchor, from, to, count)) = anchored {
            let objects = Self {
                count,
                ..self.clone()
            };
            for (from, to) in initialized.runs_meeting(start, from, to) {
                let Ok(width) = u32::try_from(to - from) else {
                    continue;
                };
                match objects.gaps_in(from - anchor, width) {
                    Some(gaps) => {
                        stale.extend(gaps.map(|(from, to)| (at(anchor + from), (to - from) as u32)))
                    }
                    None => stale.push((at(from), width)),
                }
            }
        } else {
            stale.extend(
                initialized
                    .runs_meeting(start, 0, i64::MAX)
                    .filter_map(|(from, to)| Some((at(from), u32::try_from(to - from).ok()?))),
            );
        }
        if start.base.is_local_block() {
            stale.extend(
                initialized
                    .symbolic_entries(&start.base)
                    .filter(|(entry, width)| self.may_hold_unwritten(entry, *width, None))
                    .map(|(entry, width)| (entry.clone(), width)),
            );
        }
        stale
    }

    /// The gap bytes in `0..stride * count` nothing has written.
    fn unwritten_gaps(&self) -> Option<Vec<(i64, i64)>> {
        let bytes = self.count?.checked_mul(self.padding.stride)?;
        let mut unwritten = Vec::new();
        for (mut from, to) in self.gaps_in(0, bytes)? {
            let first = self.written.partition_point(|&(_, stop)| stop <= from);
            for &(start, stop) in &self.written[first..] {
                crate::instrumentation::record_deterministic_work(1);
                if start >= to {
                    break;
                }
                if from < start {
                    unwritten.push((from, start));
                }
                from = from.max(stop);
            }
            if from < to {
                unwritten.push((from, to));
            }
        }
        Some(unwritten)
    }

    /// An offset of `pointer` from `start`, up to whole objects unless it is a
    /// constant, and the step between the offsets it can have, when all are inside these objects with
    /// `bytes` bytes after them.
    fn inside(
        &self,
        pointer: &Address,
        bytes: i64,
        assumptions: &PureFactContext,
    ) -> Option<(i64, i64)> {
        let stride = i64::from(self.padding.stride);
        let (atoms, constant) = offset_atoms_and_constant(&pointer.offset_from_base(&self.start)?);
        let (mut low, mut high) = (constant, constant);
        for atom in &atoms {
            let (least, greatest) = super::memory_state::scaled_index_bounds(atom, assumptions)?;
            (low, high) = (low.checked_add(least)?, high.checked_add(greatest)?);
        }
        let (moved, step) = steps_by(&atoms, stride)?;
        let fits = self
            .count
            .is_none_or(|count| high.saturating_add(bytes) <= i64::from(count) * stride);
        (low >= 0 && fits).then_some((constant.checked_add(moved)?, step))
    }

    /// Whether all of the `width` bytes at `pointer` are gap bytes of these
    /// objects that nothing has written, wherever its indexes land.
    fn holds_unwritten(
        &self,
        pointer: &Address,
        width: i64,
        assumptions: &PureFactContext,
    ) -> bool {
        let stride = i64::from(self.padding.stride);
        let Some((constant, step)) = self.inside(pointer, width, assumptions) else {
            return false;
        };
        let in_gap = |offset| self.padding.covers_in_one_gap(offset, width);
        if self.constant_offset(pointer).is_some() {
            return in_gap(constant)
                && !self
                    .written
                    .iter()
                    .any(|&(from, to)| from < constant + width && constant < to);
        }
        self.written.is_empty()
            && stride / step <= STEP_LIMIT
            && (0..stride / step).all(|index| in_gap(constant + index * step))
    }

    /// Whether `objects`, starting at `start` in this record's spelling, are
    /// some of these ones, and nothing has written any of these.
    fn holds_unwritten_objects(
        &self,
        objects: &Self,
        start: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        let stride = i64::from(self.padding.stride);
        self.written.is_empty()
            && self.padding == objects.padding
            && (objects.count.is_some() || self.count.is_none())
            && self
                .inside(
                    start,
                    objects.count.map_or(0, |count| i64::from(count) * stride),
                    assumptions,
                )
                .is_some_and(|(constant, step)| step == stride && constant % stride == 0)
    }

    /// The same objects, whatever has been written to them.
    fn names_the_objects_of(&self, other: &Self) -> bool {
        self.start == other.start && self.count == other.count && self.padding == other.padding
    }
}

/// The most places in one object an index may leave open before the answer is
/// the cautious one.
const STEP_LIMIT: i64 = 4096;

/// Where `atoms` can move an address to, up to whole strides: a constant and a
/// number of steps, whose length divides `stride`. `None` when an offset has no
/// scale.
fn steps_by(atoms: &[AddressOffset], stride: i64) -> Option<(i64, i64)> {
    atoms
        .iter()
        .try_fold((0i64, stride), |(moved, step), atom| {
            crate::instrumentation::record_deterministic_work(1);
            let (constant, scale) = match atom.view() {
                OffsetView::Int32Scaled { index, byte_width } if byte_width % stride != 0 => {
                    let (constant, every) =
                        crate::kernel::assumptions::index_residue_view(index.operand_view());
                    (
                        constant.checked_mul(byte_width)?,
                        every.checked_mul(byte_width)?,
                    )
                }
                OffsetView::Int32Scaled { byte_width, .. }
                | OffsetView::Int64Scaled { byte_width, .. } => (0, byte_width),
                _ => return None,
            };
            let (mut step, mut rest) = (step, scale);
            while rest != 0 {
                (step, rest) = (rest, step % rest);
            }
            Some(((moved.checked_add(constant)?) % stride, step.abs()))
        })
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
        let stale = objects.initialized_over_gaps(&self.heap.initialized);
        if !stale.is_empty() {
            changed = true;
            let record = &mut Arc::make_mut(&mut self.heap).initialized;
            for (at, width) in stale {
                record.forget(&at, width);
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
                    let stride = i64::from(padding.stride);
                    objects.padding == *padding
                        && objects
                            .steps_to(start)
                            .is_some_and(|(at, step)| step == stride && at % stride == 0)
                })
            })
    }

    /// Whether objects laid out as `padding` from `start` on claim none of the
    /// padding this memory names there: every gap of it is in one of theirs.
    pub(in crate::kernel) fn padding_is_within(
        &self,
        start: &Address,
        padding: &ObjectPadding,
    ) -> bool {
        if self.padding_lines_up(start, padding) {
            return true;
        }
        let around = PaddedObjects {
            start: start.clone(),
            count: None,
            padding: padding.clone(),
            written: Arc::from([]),
        };
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_none_or(|held| {
                held.iter().all(|objects| {
                    objects.unwritten_gaps().is_some_and(|gaps| {
                        gaps.iter().all(|&(from, to)| {
                            let gap = objects.start.with_offset(AddressOffset::add(
                                objects.start.offset.clone(),
                                AddressOffset::constant(from),
                            ));
                            !around.some_step(&gap, |at| !padding.covers_in_one_gap(at, to - from))
                        })
                    })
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

    /// Whether every padding byte that may be unwritten here, and was not
    /// already so at `earlier`, is one `earlier` does not own, so that nothing
    /// there reads it. A clause opened since may name the bytes by another
    /// pointer, or as part of other objects, than `earlier`'s record of them.
    pub(in crate::kernel) fn keeps_written_padding_of(
        &self,
        earlier: &Self,
        owned: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> bool {
        let (before, after) = (&earlier.heap.padded_objects, &self.heap.padded_objects);
        before.diff(after).all(|change| {
            crate::instrumentation::record_deterministic_work(1);
            let key = change.key();
            after.get(key).is_none_or(|objects| {
                objects
                    .iter()
                    .filter(|objects| !before.get(key).is_some_and(|held| held.contains(objects)))
                    .all(|objects| objects.were_unwritten(before, owned, assumptions))
            })
        })
    }
}

impl PaddedObjects {
    /// [`SymbolicMemory::keeps_written_padding_of`] for one record.
    fn were_unwritten(
        &self,
        before: &PaddedObjectMap,
        owned: &ResourceContext,
        assumptions: &PureFactContext,
    ) -> bool {
        let spellings = crate::kernel::functions::padded_object_spellings(&self.start, assumptions);
        let held = spellings
            .iter()
            .flat_map(|start| {
                before
                    .get(&start.object_base())
                    .into_iter()
                    .flat_map(move |held| held.iter().map(move |held| (start, held)))
            })
            .collect::<Vec<_>>();
        if held
            .iter()
            .any(|(start, held)| held.holds_unwritten_objects(self, start, assumptions))
        {
            return true;
        }
        self.unwritten_gaps().is_some_and(|gaps| {
            gaps.iter().all(|&(from, to)| {
                let at = |start: &Address, offset| {
                    start.with_offset(AddressOffset::add(
                        start.offset.clone(),
                        AddressOffset::constant(offset),
                    ))
                };
                held.iter().any(|(start, held)| {
                    held.holds_unwritten(&at(start, from), to - from, assumptions)
                }) || (from..to).all(|byte| {
                    owned
                        .memory_write_range(&at(&self.start, byte), 1, assumptions)
                        .is_none()
                })
            })
        })
    }
}

#[cfg(test)]
#[path = "object_padding_tests.rs"]
mod tests;
