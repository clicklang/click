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
    /// The spans, ordered the same way, that hold a value whose bytes Click
    /// does not know: a Rust enum, or a value of a type parameter. The value
    /// is written, yet a variant or a layout may leave some of its bytes
    /// unwritten, so none of them is written by itself.
    opaque: Arc<[(u32, u32)]>,
    /// Where `opaque` stands for one object whose size is a term, what the
    /// object is. The bytes of its values are then those no layout rule keeps
    /// apart from it. `None` for every byte from the start on.
    unsized_object: Option<UnsizedObject>,
}

/// An object whose size depends on a type parameter.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum UnsizedObject {
    /// One value, no byte of which Click knows.
    Value(TypeParameterName),
    /// A struct, some of whose fields hold such values.
    Struct(SymbolicLayoutName),
}

impl UnsizedObject {
    /// What a value of type `parameter` is.
    pub fn of(parameter: TypeParameterName) -> Self {
        SymbolicLayoutName::of_value_type(parameter).map_or(Self::Value(parameter), Self::Struct)
    }

    fn extent(self) -> crate::kernel::AccessExtent {
        crate::kernel::AccessExtent::Object(match self {
            Self::Value(parameter) => parameter,
            Self::Struct(layout) => layout.value_type(),
        })
    }
}

/// Whether field `field` may hold a byte Click does not know: it holds a
/// value of a type parameter, or a struct that may.
fn may_hold_unknown_bytes(layout: SymbolicLayoutName, field: u32) -> bool {
    layout
        .field_type(field)
        .is_none_or(|ty| matches!(ty, ProgramType::Parameter(_)))
}

impl ObjectPadding {
    /// The gaps of `count` objects from `start` on, as spans. Those of more
    /// objects than are worth telling apart, or of an unknown number, are one.
    pub(in crate::kernel) fn gaps_from(&self, start: i64, count: Option<u32>) -> Vec<(i64, i64)> {
        const OBJECT_LIMIT: u32 = 4;
        let Some(&(gap, _)) = self.gaps.first() else {
            return Vec::new();
        };
        let (stride, first) = (i64::from(self.stride), start + i64::from(gap));
        match count {
            Some(count) if count <= OBJECT_LIMIT => (0..i64::from(count))
                .flat_map(|object| {
                    self.gaps.iter().map(move |&(gap, length)| {
                        let gap = start + object * stride + i64::from(gap);
                        (gap, gap + i64::from(length))
                    })
                })
                .collect(),
            Some(count) => vec![(first, start + i64::from(count) * stride)],
            None => vec![(first, i64::MAX)],
        }
    }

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
        Self::of_gaps(stride, gaps)
    }

    /// `padding` with the `opaque` spans of each object of `stride` bytes.
    pub fn with_opaque(
        padding: Option<Self>,
        stride: u32,
        opaque: Vec<(u32, u32)>,
    ) -> Option<Self> {
        if opaque.is_empty() {
            return padding;
        }
        let gaps = padding.map_or_else(|| Arc::from([]), |padding| padding.gaps);
        Some(Self {
            stride,
            gaps,
            opaque: opaque.into(),
            unsized_object: None,
        })
    }

    /// Values whose size depends on a type parameter: every byte from the
    /// start on may be one of theirs, or of the one `object` there.
    pub fn opaque_of_unknown_size(object: Option<UnsizedObject>) -> Self {
        Self {
            stride: 1,
            gaps: Arc::from([]),
            opaque: Arc::from([(0, 1)]),
            unsized_object: object,
        }
    }

    /// The spans of a local struct of this layout.
    pub(in crate::kernel) fn opaque_values_of(layout: &AggregateLayout) -> Option<Self> {
        let is_opaque =
            |field: &&AggregateField| matches!(field.program_type(), ProgramType::Parameter(_));
        let Some(size) = layout.size().bytes() else {
            return layout
                .fields()
                .iter()
                .any(|field| is_opaque(&field))
                .then(|| {
                    let object = match layout.size() {
                        LayoutSize::Of(layout) => Some(UnsizedObject::Struct(layout)),
                        LayoutSize::Bytes(_) => None,
                    };
                    Self::opaque_of_unknown_size(object)
                });
        };
        let opaque = layout
            .fields()
            .iter()
            .filter(is_opaque)
            .map(|field| (field.offset_bytes(), field.program_type().byte_width()))
            .filter(|&(_, width)| width > 1)
            .collect();
        Self::with_opaque(None, size, opaque)
    }

    /// The parts of one field, `offset..offset + length`, that a clause over
    /// these objects claims as bytes: a value held at its own type claims
    /// none. One search, then the spans the field meets.
    pub(in crate::kernel) fn claimed_bytes(&self, offset: u32, length: u32) -> Vec<(u32, u32)> {
        crate::instrumentation::record_deterministic_work(1);
        let object = offset - offset % self.stride;
        let (mut at, end) = (offset, offset.saturating_add(length));
        let mut claimed = Vec::new();
        let first = self
            .opaque
            .partition_point(|&(start, bytes)| object + start + bytes <= offset);
        for &(start, bytes) in &self.opaque[first..] {
            let start = object + start;
            if start >= end {
                break;
            }
            crate::instrumentation::record_deterministic_work(1);
            if start > at {
                claimed.push((at, start - at));
            }
            at = (start + bytes).min(end);
        }
        if at < end {
            claimed.push((at, end - at));
        }
        claimed
    }

    /// Whether every byte of each object belongs to a value held at its own
    /// type.
    pub(in crate::kernel) fn is_all_opaque(&self) -> bool {
        *self.opaque == [(0, self.stride)]
    }

    pub(in crate::kernel) fn has_gaps(&self) -> bool {
        !self.gaps.is_empty()
    }

    /// The values whose bytes Click does not know, without the gaps.
    pub(in crate::kernel) fn unknown_values(&self) -> Option<Self> {
        (!self.opaque.is_empty()).then(|| Self {
            gaps: Arc::from([]),
            ..self.clone()
        })
    }

    /// The spans as gaps, for the questions asked of either.
    fn opaque_as_gaps(&self) -> Self {
        Self {
            stride: self.stride,
            gaps: self.opaque.clone(),
            opaque: Arc::from([]),
            unsized_object: self.unsized_object,
        }
    }

    /// The gaps of one object of `stride` bytes, as [`Self::outside_runs`]
    /// orders them. `None` when there are none.
    pub(in crate::kernel) fn of_gaps(stride: u32, gaps: Vec<(u32, u32)>) -> Option<Self> {
        (!gaps.is_empty()).then(|| Self {
            stride,
            gaps: gaps.into(),
            opaque: Arc::from([]),
            unsized_object: None,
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
        crate::instrumentation::record_deterministic_work(1);
        let after_start = self
            .gaps
            .partition_point(|&(gap, bytes)| i64::from(gap) + i64::from(bytes) <= start);
        // An access may run into the next object.
        self.gaps
            .get(after_start)
            .is_some_and(|&(gap, _)| i64::from(gap) < end)
            || self
                .gaps
                .first()
                .is_some_and(|&(gap, _)| i64::from(gap) + stride < end)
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
    pub(in crate::kernel) fn have_gaps(&self) -> bool {
        self.padding.has_gaps()
    }

    /// These objects with each value whose bytes Click does not know as a gap.
    fn opaque_as_gaps(&self) -> Self {
        Self {
            start: self.start.clone(),
            count: self.count,
            padding: self.padding.opaque_as_gaps(),
            written: Arc::from([]),
        }
    }

    /// Whether each gap lies in one of objects laid out as `padding` from
    /// `start` on.
    fn lies_in(&self, start: &Address, padding: &ObjectPadding) -> bool {
        let outer = Self {
            start: start.clone(),
            count: None,
            padding: padding.clone(),
            written: Arc::from([]),
        };
        let stride = i64::from(padding.stride);
        let Some((at, to)) = outer.placed(&self.start, None) else {
            return false;
        };
        if at != to {
            return false;
        }
        if self.padding == *padding && at % stride == 0 {
            return true;
        }
        self.count
            .and_then(|count| count.checked_mul(self.padding.stride))
            .and_then(|bytes| self.gaps_in(0, bytes))
            .is_some_and(|mut gaps| {
                gaps.all(|(from, to)| {
                    crate::instrumentation::record_deterministic_work(1);
                    let (from, length) = ((at + from).rem_euclid(stride), to - from);
                    let after = padding
                        .gaps
                        .partition_point(|&(gap, _)| i64::from(gap) <= from);
                    after.checked_sub(1).is_some_and(|holding| {
                        let (gap, bytes) = padding.gaps[holding];
                        from + length <= i64::from(gap) + i64::from(bytes)
                    })
                })
            })
    }

    /// The offsets from `start` an access at `pointer` may begin at, up to
    /// whole objects. `None` is anywhere.
    fn placed(
        &self,
        pointer: &Address,
        assumptions: Option<&PureFactContext>,
    ) -> Option<(i64, i64)> {
        let stride = i64::from(self.padding.stride);
        let (atoms, constant) = match pointer.offset_from_base(&self.start) {
            Some(displacement) => offset_atoms_and_constant(&displacement),
            // An index in the start alone moves it by whole objects or not.
            None => {
                let (from, start) = offset_atoms_and_constant(&self.start.offset);
                let (mut atoms, at) = offset_atoms_and_constant(&pointer.offset);
                let mut moves = Vec::new();
                for atom in from {
                    match atoms.iter().position(|held| *held == atom) {
                        Some(shared) => {
                            atoms.remove(shared);
                        }
                        None => moves.push(atom),
                    }
                }
                let whole = |atom: &AddressOffset| {
                    index_scale(atom).is_some_and(|scale| scale % stride == 0)
                };
                if pointer.base != self.start.base || !moves.iter().all(whole) {
                    return None;
                }
                (atoms, at.checked_sub(start)?)
            }
        };
        let mut placed = (constant, constant);
        for atom in &atoms {
            crate::instrumentation::record_deterministic_work(1);
            let scale = index_scale(atom)?;
            if scale % stride == 0 {
                continue;
            }
            let (low, high) = placed_index(atom, stride, assumptions?)?;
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
        if self.padding.gaps.is_empty() {
            return false;
        }
        if let Some(offset) = self.constant_offset(pointer) {
            return !(self.padding.unsized_object.is_some()
                && self.lies_in_another_field(pointer, width))
                && !self.misses_the_objects(offset, width)
                && self.padding.meets(offset, offset, width)
                && !self.covers(offset, width);
        }
        self.placed(pointer, assumptions)
            .is_none_or(|(low, high)| self.padding.meets(low, high, width))
            && !self.lies_in_another_field(pointer, width)
            && !assumptions.is_some_and(|assumptions| self.lie_apart(pointer, width, assumptions))
    }

    /// Whether a symbolic layout puts the `width` bytes at `pointer` in a field
    /// that holds none of these values: a plain field of the struct these are,
    /// or a field beside the one these lie in. Decided by lookup on the terms.
    pub(in crate::kernel) fn lies_in_another_field(&self, pointer: &Address, width: u32) -> bool {
        if pointer.base != self.start.base {
            return false;
        }
        crate::instrumentation::record_deterministic_work(1);
        if let Some(UnsizedObject::Struct(layout)) = self.padding.unsized_object
            && let Some(place) =
                layout.place_in_object(Some(&self.start.offset), &pointer.offset, width)
        {
            return match place {
                PlaceInLayout::Field(field) => !may_hold_unknown_bytes(layout, field),
                PlaceInLayout::Prefix(offset) => {
                    crate::instrumentation::record_deterministic_work(layout.field_count() as usize);
                    let end = offset.checked_add(width);
                    (0..layout.field_count()).any(|field| {
                        !may_hold_unknown_bytes(layout, field)
                            && layout.field_offset(field).bytes().is_some_and(|start| {
                                let bytes = layout.field_extent(field).bytes();
                                start <= offset
                                    && end.is_some_and(|end| {
                                        bytes.is_some_and(|bytes| end <= start + bytes)
                                    })
                            })
                    })
                }
            };
        }
        let extent = match (self.padding.unsized_object, self.count) {
            (Some(object), _) => object.extent(),
            (None, Some(count)) => match count.checked_mul(self.padding.stride) {
                Some(bytes) => crate::kernel::AccessExtent::Bytes(bytes),
                None => return false,
            },
            (None, None) => return false,
        };
        SymbolicLayoutName::field_displacement(&self.start.offset).is_some_and(
            |(object, layout, held)| {
                layout.field_offset(held).bytes().is_none()
                    && layout.within_field(held, extent)
                    && layout
                        .place_in_object(object, &pointer.offset, width)
                        .is_some_and(|place| place != PlaceInLayout::Field(held))
            },
        )
    }

    /// Whether these are, or have as a field, one value of type `parameter`,
    /// whose size is a term, at `pointer`.
    fn hold_unsized_value(&self, pointer: &Address, parameter: TypeParameterName) -> bool {
        match self.padding.unsized_object {
            None => {
                self.count.is_none()
                    && self.padding.stride == 1
                    && self.opaque_as_gaps().has_gap_over(pointer, 1)
            }
            Some(object) if self.start == *pointer => object == UnsizedObject::of(parameter),
            Some(UnsizedObject::Struct(layout)) => {
                pointer.base == self.start.base
                    && SymbolicLayoutName::field_displacement(&pointer.offset).is_some_and(
                        |(object, field_layout, field)| {
                            field_layout == layout
                                && object
                                    .map_or(self.start.offset.as_const() == Some(0), |object| {
                                        *object == self.start.offset
                                    })
                                && layout.field_type(field)
                                    == Some(ProgramType::Parameter(parameter))
                        },
                    )
            }
            Some(UnsizedObject::Value(_)) => false,
        }
    }

    /// Whether every place the bounds of its indices give `pointer` is before
    /// these objects or past the last of them. [`Self::placed`] is up to whole
    /// objects, so it cannot tell.
    fn lie_apart(&self, pointer: &Address, width: u32, assumptions: &PureFactContext) -> bool {
        self.count.is_some()
            && pointer
                .offset_from_base(&self.start)
                .and_then(|offset| assumptions.indexed_byte_displacement(&offset))
                .is_some_and(|(low, high)| {
                    high.saturating_add(i64::from(width)) <= 0
                        || (low >= 0 && self.misses_the_objects(low, width))
                })
    }

    /// Whether every gap byte of `offset..offset + width` was written. The
    /// written intervals also hold field bytes, so an access across both is
    /// asked about its gaps alone.
    fn covers(&self, offset: i64, width: u32) -> bool {
        self.gaps_in(offset, width)
            .is_some_and(|mut gaps| gaps.all(|(start, end)| self.written_over(start, end)))
    }

    fn written_over(&self, start: i64, end: i64) -> bool {
        holds_interval(&self.written, start, end)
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
        let mut written = self.written.to_vec();
        add_interval(&mut written, offset, offset + i64::from(width));
        self.written = written.into();
    }

    fn unwrite(&mut self, start: i64, end: i64) {
        crate::instrumentation::record_deterministic_work(self.written.len() + 1);
        self.written = without_interval(&self.written, start, end);
    }

    /// The gaps these objects may have at each place an index in their start
    /// can put them, repeated as often as it moves. `None` when the places
    /// overlap, or nothing is known of them.
    fn repeated_where_it_may_start(&self) -> Option<Self> {
        let (atoms, _) = offset_atoms_and_constant(&self.start.offset);
        let mut period = 0;
        for atom in &atoms {
            let scale = index_scale(atom)?;
            period = gcd(period, scale);
        }
        let stride = i64::from(self.padding.stride);
        let padding = if period % stride == 0 {
            self.padding.clone()
        } else {
            let bytes = i64::from(self.count?) * stride;
            if bytes > period {
                return None;
            }
            let gaps = self
                .gaps_in(0, u32::try_from(bytes).ok()?)?
                .map(|(from, to)| (from as u32, (to - from) as u32))
                .collect();
            ObjectPadding::of_gaps(u32::try_from(period).ok()?, gaps)?
        };
        Some(Self {
            count: None,
            padding,
            ..self.clone()
        })
    }

    /// The gaps, as offsets from `at` and lengths, that `width` bytes at `at`
    /// may meet; `repeated` is [`Self::repeated_where_it_may_start`]. `None`
    /// is all of the bytes.
    fn gaps_met_by(
        &self,
        repeated: Option<&Self>,
        at: &Address,
        width: u32,
    ) -> Option<Vec<(u32, u32)>> {
        crate::instrumentation::record_deterministic_work(1);
        let (objects, from) = match self.constant_offset(at) {
            Some(offset) => (self, offset),
            None => {
                let repeated = repeated?;
                let (from, to) = repeated.placed(at, None)?;
                if from != to {
                    return None;
                }
                (
                    repeated,
                    from.rem_euclid(i64::from(repeated.padding.stride)),
                )
            }
        };
        let gaps = objects.gaps_in(from, width)?;
        Some(
            gaps.map(|(start, end)| ((start - from) as u32, (end - start) as u32))
                .collect(),
        )
    }

    /// The same objects, whatever has been written to them.
    fn names_the_objects_of(&self, other: &Self) -> bool {
        self.start == other.start && self.count == other.count && self.padding == other.padding
    }
}

/// Whether one of the ascending `intervals` holds `start..end`.
fn holds_interval(intervals: &[(i64, i64)], start: i64, end: i64) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let at = intervals.partition_point(|&(_, stop)| stop < end);
    intervals.get(at).is_some_and(|&(from, _)| from <= start)
}

/// Adds `start..end`, joined with the intervals it meets or touches.
fn add_interval(intervals: &mut Vec<(i64, i64)>, mut start: i64, mut end: i64) {
    crate::instrumentation::record_deterministic_work(intervals.len() + 1);
    let first = intervals.partition_point(|&(_, stop)| stop < start);
    let last = intervals.partition_point(|&(from, _)| from <= end);
    for &(from, stop) in &intervals[first..last] {
        start = start.min(from);
        end = end.max(stop);
    }
    intervals.splice(first..last, [(start, end)]);
}

fn without_interval(intervals: &[(i64, i64)], start: i64, end: i64) -> Arc<[(i64, i64)]> {
    intervals
        .iter()
        .flat_map(|&(from, to)| [(from, to.min(start)), (from.max(end), to)])
        .filter(|(from, to)| from < to)
        .collect()
}

/// The least and greatest byte offsets one scaled index gives, up to whole
/// objects of `stride` bytes. `p[8 * i + 4]` is byte 4 of an 8-byte object
/// whatever `i` is.
fn placed_index(
    atom: &AddressOffset,
    stride: i64,
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    let whole = super::memory_state::scaled_index_bounds(atom, assumptions);
    let written = match atom.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width > 0 => {
            // The index moves the address by whole objects each time it
            // grows by this much.
            let modulus = stride / gcd(stride, byte_width);
            written_index(index.operand_view(), modulus, assumptions, &mut 16).and_then(
                |(low, high)| {
                    let ends = (low.checked_mul(byte_width)?, high.checked_mul(byte_width)?);
                    Some(ends)
                },
            )
        }
        _ => None,
    };
    let span = |bounds: &(i64, i64)| i128::from(bounds.1) - i128::from(bounds.0);
    [whole, written].into_iter().flatten().min_by_key(span)
}

/// Bounds on a 32-bit index up to a multiple of `modulus`, from the sums and
/// constant products it is written with. Those may wrap by 2^32, which is a
/// multiple of a power of two; for another modulus the facts must bound them.
/// `nodes` bounds the walk, which could otherwise visit a shared operand
/// again and again.
fn written_index(
    index: MachineOperandView<'_>,
    modulus: i64,
    assumptions: &PureFactContext,
    nodes: &mut u32,
) -> Option<(i64, i64)> {
    *nodes = nodes.checked_sub(1)?;
    crate::instrumentation::record_deterministic_work(1);
    let constant =
        |term: MachineOperandView<'_>| term.word32_constant().map(|value| i64::from(value as i32));
    if let Some(value) = constant(index) {
        return Some((value, value));
    }
    if let Some((MachineIntegerType::Int32, operator, [left, right])) = index.binary()
        && ((modulus.count_ones() == 1 && modulus <= 1 << 31)
            || stays_in_int32(operator, left, right, assumptions))
    {
        match operator {
            MachineBinaryOp::Add | MachineBinaryOp::Subtract => {
                let left = written_index(left, modulus, assumptions, nodes)?;
                let right = written_index(right, modulus, assumptions, nodes)?;
                return if operator == MachineBinaryOp::Add {
                    Some((left.0.checked_add(right.0)?, left.1.checked_add(right.1)?))
                } else {
                    Some((left.0.checked_sub(right.1)?, left.1.checked_sub(right.0)?))
                };
            }
            MachineBinaryOp::Multiply => {
                let (factor, other) = match (constant(left), constant(right)) {
                    (Some(factor), _) => (factor, right),
                    (None, Some(factor)) => (factor, left),
                    (None, None) => return assumptions.signed_interval_view(index),
                };
                if factor % modulus == 0 {
                    return Some((0, 0));
                }
                let (low, high) = written_index(other, modulus, assumptions, nodes)?;
                let ends = (low.checked_mul(factor)?, high.checked_mul(factor)?);
                return Some((ends.0.min(ends.1), ends.0.max(ends.1)));
            }
            _ => {}
        }
    }
    assumptions.signed_interval_view(index)
}

/// The bytes one step of a scaled index moves an address.
fn index_scale(atom: &AddressOffset) -> Option<i64> {
    match atom.view() {
        OffsetView::Int32Scaled { byte_width, .. } | OffsetView::Int64Scaled { byte_width, .. } => {
            Some(byte_width)
        }
        _ => None,
    }
}

fn gcd(left: i64, right: i64) -> i64 {
    let (mut left, mut right) = (left.abs(), right.abs());
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

/// Whether the facts bound the operands so that the result does not wrap.
fn stays_in_int32(
    operator: MachineBinaryOp,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let (Some(left), Some(right)) = (
        assumptions.signed_interval_view(left),
        assumptions.signed_interval_view(right),
    ) else {
        return false;
    };
    let corners = [
        (left.0, right.0),
        (left.0, right.1),
        (left.1, right.0),
        (left.1, right.1),
    ];
    corners.into_iter().all(|(left, right)| {
        match operator {
            MachineBinaryOp::Add => left.checked_add(right),
            MachineBinaryOp::Subtract => left.checked_sub(right),
            MachineBinaryOp::Multiply => left.checked_mul(right),
            _ => None,
        }
        .is_some_and(|value| i32::try_from(value).is_ok())
    })
}

/// Every padded object the memory's clauses name, by the pointer each start
/// was computed from.
///
/// A value a store left at a nonzero constant offset from its object is under
/// its own address instead, alone: a struct with many such fields then costs a
/// store or a question one index lookup, not a walk over the others. No two of
/// one object overlap, so the nearest at or before an address is the only one
/// that can hold it. One that would overlap goes with the object's clauses.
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

/// The object `pointer` is a nonzero constant offset into, and the offset.
fn constant_place(pointer: &Address) -> Option<(Address, i64)> {
    let object = pointer.object_base();
    let offset = pointer.offset_from_base(&object)?.as_const()?;
    (offset != 0 && at_constant(&object, offset) == *pointer).then_some((object, offset))
}

fn at_constant(object: &Address, offset: i64) -> Address {
    object.with_offset(AddressOffset::add(
        object.offset.clone(),
        AddressOffset::constant(offset),
    ))
}

/// The stored value nearest `offset` in `object`, at or before it or after it:
/// its offset and width.
fn nearest_stored_value(
    objects: &PaddedObjectMap,
    object: &Address,
    offset: i64,
    after: bool,
) -> Option<(i64, i64)> {
    crate::instrumentation::record_deterministic_work(1);
    let place = |(at, held): (&Address, &Arc<[PaddedObjects]>)| {
        let (base, offset) = constant_place(at)?;
        (base == *object).then(|| (offset, i64::from(held[0].padding.stride)))
    };
    let key = at_constant(object, offset);
    if after {
        use std::ops::Bound::{Excluded, Unbounded};
        objects
            .range((Excluded(key), Unbounded))
            .find(|(at, _)| *at != object)
            .and_then(place)
    } else {
        objects
            .range(..=key)
            .rev()
            .find(|(at, _)| *at != object)
            .and_then(place)
    }
}

/// Whether a value stored in `object` meets `offset..offset + width`.
fn stored_value_meets(
    objects: &PaddedObjectMap,
    object: &Address,
    offset: i64,
    width: u32,
) -> bool {
    nearest_stored_value(objects, object, offset, false)
        .is_some_and(|(at, bytes)| at + bytes > offset)
        || nearest_stored_value(objects, object, offset, true)
            .is_some_and(|(at, _)| at < offset + i64::from(width))
}

/// Adds `value`, one object that is all one stored value, under its own
/// address. Whether it could: see [`PaddedObjectMap`].
fn insert_stored_value(objects: &mut PaddedObjectMap, value: &PaddedObjects) -> bool {
    if value.count != Some(1) || !value.padding.is_all_opaque() {
        return false;
    }
    let Some((object, offset)) = constant_place(&value.start) else {
        return false;
    };
    if let Some(held) = objects.get(&value.start) {
        return held[..] == std::slice::from_ref(value)[..];
    }
    if stored_value_meets(objects, &object, offset, value.padding.stride) {
        return false;
    }
    objects.insert(value.start.clone(), Arc::from([value.clone()]));
    true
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
        let value = PaddedObjects {
            start: start.clone(),
            ..held.clone()
        };
        if insert_stored_value(&mut mapped, &value) {
            continue;
        }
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
            // A value one arm stored may overlap one another arm did.
            if let [value] = &added[..]
                && let Some((object, _)) = constant_place(key)
            {
                if !insert_stored_value(&mut joined, value) {
                    let mut objects = joined
                        .get(&object)
                        .map_or_else(Vec::new, |objects| objects.to_vec());
                    objects.push(value.clone());
                    joined.insert(object, objects.into());
                }
                continue;
            }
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

/// The bytes of values Click does not know that a call left written, by the
/// object they are in: ascending, disjoint, non-adjacent intervals from it.
/// Whatever puts another such value there takes them out.
pub(in crate::kernel) type KnownByteMap = HashedOrdMap<Address, Arc<[(i64, i64)]>>;

/// The bytes every arm of a join knows. Visits only what differs.
pub(in crate::kernel) fn join_known_bytes<'a>(
    first: &KnownByteMap,
    others: impl Iterator<Item = &'a KnownByteMap>,
) -> KnownByteMap {
    let mut joined = first.clone();
    for other in others {
        for change in first.diff(other) {
            crate::instrumentation::record_deterministic_work(1);
            let held = |known: &KnownByteMap| known.get(change.key()).cloned().unwrap_or_default();
            let common = intersection(&held(&joined), &held(other));
            joined.insert(change.key().clone(), common);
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
    /// Gives each of `states` the padded objects of all, as
    /// [`join_padded_objects`] does: a state only forgets padding by it.
    pub(in crate::kernel) fn share_padded_objects(states: Vec<&mut Self>) {
        let Some((first, others)) = states.split_first() else {
            return;
        };
        let objects = |state: &Self| state.memory().heap.padded_objects.clone();
        let of_first = objects(first);
        let of_others = others.iter().map(|state| objects(state));
        let of_others = of_others.collect::<Vec<_>>();
        // The maps share what no exit changed, which a difference skips.
        let same = |left: &PaddedObjectMap, right| left.diff(right).next().is_none();
        if of_others.iter().all(|other| same(&of_first, other)) {
            return;
        }
        let joined = join_padded_objects(&of_first, of_others.iter());
        for state in states {
            if same(&state.memory().heap.padded_objects, &joined) {
                continue;
            }
            let mut memory = state.memory().clone();
            let base = intern_derivation_base(&mut memory);
            Arc::make_mut(&mut memory.heap).padded_objects = joined.clone();
            record_memory_derivation(&mut memory, MemoryDerivation::CellObserved { base });
            let shared = state.viewing_memory_at_point(memory);
            let before = std::mem::replace(state, shared);
            state.continue_held_since(&before);
        }
    }

    /// This entry with the padding of the objects each clause names unwritten,
    /// under every name `assumptions` gives them.
    pub fn with_clause_padding(
        self,
        clauses: &[(MemoryRange, ObjectPadding)],
        assumptions: &PureFactContext,
    ) -> Self {
        if clauses.is_empty() {
            return self;
        }
        self.opening_object_padding(clauses.iter().flat_map(|(range, padding)| {
            crate::kernel::functions::opened_padding(range, padding, assumptions)
        }))
    }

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
        if !padding.opaque.is_empty() {
            changed = !self.heap.known_bytes.is_empty();
            let bytes = count.and_then(|count| count.checked_mul(padding.stride));
            self.forget_known_bytes(start, bytes);
        }
        let own_block = start.base.is_local_block() || matches!(start.base, AddressBase::Heap(_));
        let constant = start.offset.as_const();
        if constant.is_some() || own_block {
            let repeated = objects.repeated_where_it_may_start();
            // An index may put the objects anywhere in the block.
            let (first, end) = constant.map_or((0, i64::MAX), |offset| {
                let end = count.map_or(i64::MAX, |count| {
                    offset.saturating_add(i64::from(count) * i64::from(padding.stride))
                });
                (offset, end)
            });
            let initialized = &self.heap.initialized;
            let at_constants =
                initialized
                    .runs_meeting(start, first, end)
                    .filter_map(|(from, to)| {
                        let at = start.with_offset(AddressOffset::constant(from));
                        Some((at, u32::try_from(to - from).ok()?))
                    });
            let at_indices = own_block
                .then(|| initialized.indexed_runs(&start.base))
                .into_iter()
                .flatten()
                .map(|(at, width)| (at.clone(), width));
            let stale = at_constants
                .chain(at_indices)
                .filter_map(|(at, width)| {
                    let gaps = objects.gaps_met_by(repeated.as_ref(), &at, width);
                    (gaps.as_ref().is_none_or(|gaps| !gaps.is_empty()))
                        .then(|| (at, width, gaps.unwrap_or_else(|| vec![(0, width)])))
                })
                .collect::<Vec<_>>();
            if !stale.is_empty() {
                changed = true;
                let record = &mut Arc::make_mut(&mut self.heap).initialized;
                for (at, width, gaps) in stale {
                    if at.offset.as_const().is_some() {
                        for (from, length) in gaps {
                            record.forget(&at.offset_by_bytes(from), length);
                        }
                        continue;
                    }
                    // A run at an index is one entry: keep what is between.
                    record.forget(&at, width);
                    let mut kept = 0;
                    for (from, length) in gaps.into_iter().chain([(width, 0)]) {
                        record.record(&at.offset_by_bytes(kept), from - kept);
                        kept = from + length;
                    }
                }
            }
        }
        // A local records its own unwritten gaps, and nothing of its values.
        let objects = if start.base.is_local_block() {
            if padding.opaque.is_empty() {
                return changed;
            }
            PaddedObjects {
                padding: ObjectPadding {
                    gaps: Arc::from([]),
                    ..padding.clone()
                },
                ..objects
            }
        } else {
            objects
        };
        let key = start.object_base();
        let held = self.heap.padded_objects.get(&key);
        if held.is_some_and(|held| held.contains(&objects)) {
            return changed;
        }
        // Objects inside ones already named only lose what was written.
        let inside = |held: &PaddedObjects, bytes: i64| {
            let stride = i64::from(padding.stride);
            held.padding == *padding
                && held.constant_offset(start).is_some_and(|from| {
                    from >= 0
                        && from % stride == 0
                        && held
                            .count
                            .is_none_or(|held| from + bytes <= i64::from(held) * stride)
                })
        };
        if let Some(bytes) = count.map(|count| i64::from(count) * i64::from(padding.stride))
            && let Some(held) = held.filter(|held| held.iter().any(|held| inside(held, bytes)))
        {
            let mut entries = held.to_vec();
            for held in &mut entries {
                if let Some(offset) = held.constant_offset(start) {
                    held.unwrite(offset, offset + bytes);
                }
            }
            if entries[..] == held[..] {
                return changed;
            }
            Arc::make_mut(&mut self.heap)
                .padded_objects
                .insert(key, entries.into());
            return true;
        }
        let mut entries = held.map_or_else(Vec::new, |held| held.to_vec());
        entries.retain(|held| !held.names_the_objects_of(&objects));
        entries.push(objects);
        Arc::make_mut(&mut self.heap)
            .padded_objects
            .insert(key, entries.into());
        true
    }

    /// The object a struct assignment to `target`, laid out with `padding`,
    /// may leave the padding of unwritten, where `target` is in a local or a
    /// heap block this memory has. An index may put it at any element, so there
    /// it is all of them, as where `indexed` says one was left out of `target`.
    pub(in crate::kernel) fn assigned_struct_in_own_block(
        &self,
        target: &Address,
        indexed: bool,
        padding: ObjectPadding,
    ) -> Option<(Address, Option<u32>, ObjectPadding)> {
        let own = target.base.is_local_block() || matches!(target.base, AddressBase::Heap(_));
        if !own || !self.has_block(&target.base) {
            return None;
        }
        if !indexed && target.offset.as_const().is_some() {
            return Some((target.clone(), Some(1), padding));
        }
        let (_, constant) = offset_atoms_and_constant(&target.offset);
        let first = constant.rem_euclid(i64::from(padding.stride));
        let first = Address::new(target.base.clone(), AddressOffset::constant(first));
        Some((first, None, padding))
    }

    /// The padded objects opened clauses named here, but for a local's.
    pub(in crate::kernel) fn padded_clause_objects(
        &self,
    ) -> Vec<(Address, Option<u32>, ObjectPadding)> {
        let held = self.heap.padded_objects.iter();
        held.flat_map(|(_, objects)| objects.iter())
            .map(|objects| {
                crate::instrumentation::record_deterministic_work(1);
                (
                    objects.start.clone(),
                    objects.count,
                    objects.padding.clone(),
                )
            })
            .collect()
    }

    /// The one gap layout of the padded objects `pointer` lies in.
    pub(in crate::kernel) fn padding_at(&self, pointer: &Address) -> Option<&ObjectPadding> {
        let held = self.heap.padded_objects.get(&pointer.object_base())?;
        let first = &held.first()?.padding;
        held.iter()
            .all(|objects| objects.padding == *first)
            .then_some(first)
    }

    /// Records that a call wrote each of the `bytes` bytes at `start`, where
    /// they may be of a value Click does not know. A clause over them says so.
    pub(in crate::kernel) fn with_known_bytes(
        mut self,
        start: &Address,
        bytes: u32,
        assumptions: &PureFactContext,
    ) -> Self {
        if !self.has_padded_objects() {
            return self;
        }
        for name in crate::kernel::functions::padded_object_spellings(&self, start, assumptions) {
            let object = name.object_base();
            let Some(offset) = name.offset_from_base(&object).and_then(|at| at.as_const()) else {
                continue;
            };
            if !self.may_meet_opaque_value(&name, bytes, assumptions) {
                continue;
            }
            let base = intern_derivation_base(&mut self);
            let known = &mut Arc::make_mut(&mut self.heap).known_bytes;
            let mut record = known
                .get(&object)
                .map_or_else(Vec::new, |held| held.to_vec());
            add_interval(&mut record, offset, offset + i64::from(bytes));
            known.insert(object, record.into());
            record_memory_derivation(&mut self, MemoryDerivation::CellObserved { base });
        }
        self
    }

    /// Another value may be in the `bytes` bytes at `start`, or in all from
    /// there on. Any other object may be the same storage by another name, so
    /// this keeps nothing of one.
    pub(in crate::kernel) fn forget_known_bytes(&mut self, start: &Address, bytes: Option<u32>) {
        if self.heap.known_bytes.is_empty() {
            return;
        }
        let object = start.object_base();
        let from = start.offset_from_base(&object).and_then(|at| at.as_const());
        let mut kept = KnownByteMap::default();
        if let (Some(from), Some(held)) = (from, self.heap.known_bytes.get(&object)) {
            crate::instrumentation::record_deterministic_work(held.len() + 1);
            let end = bytes.map_or(i64::MAX, |bytes| from.saturating_add(i64::from(bytes)));
            kept.insert(object, without_interval(held, from, end));
        }
        Arc::make_mut(&mut self.heap).known_bytes = kept;
    }

    /// This memory with no byte of a value Click does not know as known.
    pub(in crate::kernel) fn without_known_bytes(mut self) -> Self {
        if !self.heap.known_bytes.is_empty() {
            let base = intern_derivation_base(&mut self);
            Arc::make_mut(&mut self.heap).known_bytes = Default::default();
            record_memory_derivation(&mut self, MemoryDerivation::CellObserved { base });
        }
        self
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

    /// The local struct `object` of `layout`, whose fields may hold values
    /// whose bytes Click does not know.
    pub(in crate::kernel) fn with_opaque_values_of(
        self,
        object: &Address,
        layout: &AggregateLayout,
    ) -> Self {
        match ObjectPadding::opaque_values_of(layout) {
            Some(values) => {
                // Of unknown size, the bytes run on from the start.
                let count = layout.size().bytes().map(|_| 1);
                self.with_object_padding(object, count, &values)
            }
            None => self,
        }
    }

    /// Records that `pointer` now holds a value of `ty`, where Click does not
    /// know the bytes of one.
    pub(super) fn open_opaque_value(&mut self, pointer: &Address, ty: ProgramType) {
        let ProgramType::Parameter(parameter) = ty else {
            return;
        };
        let bytes = (!parameter.has_abstract_size()).then(|| ty.byte_width());
        self.forget_known_bytes(pointer, bytes);
        let padding = if parameter.has_abstract_size() {
            Some(ObjectPadding::opaque_of_unknown_size(Some(
                UnsizedObject::of(parameter),
            )))
        } else {
            let width = ty.byte_width();
            ObjectPadding::with_opaque(
                None,
                width,
                (width > 1).then_some((0, width)).into_iter().collect(),
            )
        };
        if let Some(padding) = padding {
            // A clause over the object, or an earlier store, may say it.
            let is_recorded = self
                .heap
                .padded_objects
                .get(&pointer.object_base())
                .is_some_and(|held| {
                    held.iter().any(|objects| {
                        !objects.padding.opaque.is_empty()
                            && if parameter.has_abstract_size() {
                                objects.hold_unsized_value(pointer, parameter)
                            } else {
                                objects.padding.unsized_object.is_none()
                                    && objects
                                        .opaque_as_gaps()
                                        .has_gap_over(pointer, padding.stride)
                            }
                    })
                });
            if is_recorded {
                return;
            }
            let count = (!parameter.has_abstract_size()).then_some(1);
            let value = PaddedObjects {
                start: pointer.clone(),
                count,
                padding: padding.clone(),
                written: Arc::from([]),
            };
            // Unchanged where an earlier store left the same record.
            if self
                .heap
                .padded_objects
                .get(pointer)
                .is_some_and(|held| held.contains(&value))
            {
                return;
            }
            if !insert_stored_value(&mut Arc::make_mut(&mut self.heap).padded_objects, &value) {
                self.open_padding(pointer, count, &padding);
            }
        }
    }

    /// Whether each value whose bytes Click does not know, of the objects this
    /// memory names at `start`, is one that objects laid out as `padding` from
    /// there on hold too.
    pub(in crate::kernel) fn opaque_values_lie_in(
        &self,
        start: &Address,
        padding: &ObjectPadding,
    ) -> bool {
        let padding = padding.opaque_as_gaps();
        let object = start.object_base();
        let lies = |held: &Arc<[PaddedObjects]>| {
            held.iter()
                .filter(|objects| !objects.padding.opaque.is_empty())
                .all(|objects| objects.opaque_as_gaps().lies_in(start, &padding))
        };
        self.heap.padded_objects.get(&object).is_none_or(lies)
            && self
                .heap
                .padded_objects
                .range(at_constant(&object, i64::MIN)..=at_constant(&object, i64::MAX))
                .filter(|(at, _)| **at != object)
                .all(|(_, held)| {
                    crate::instrumentation::record_deterministic_work(1);
                    lies(held)
                })
    }

    /// Whether any of the `width` bytes at `at` may belong to a value whose
    /// bytes Click does not know.
    pub(in crate::kernel) fn may_meet_opaque_value(
        &self,
        at: &Address,
        width: u32,
        assumptions: &PureFactContext,
    ) -> bool {
        let object = at.object_base();
        let objects = &self.heap.padded_objects;
        let offset = at.offset_from_base(&object).and_then(|at| at.as_const());
        if let (Some(offset), Some(known)) = (offset, self.heap.known_bytes.get(&object))
            && holds_interval(known, offset, offset.saturating_add(i64::from(width)))
        {
            return false;
        }
        // An address not at a constant offset may be any value of the object.
        let meets_stored_value = match offset {
            Some(offset) => stored_value_meets(objects, &object, offset, width),
            None => nearest_stored_value(objects, &object, i64::MIN, true).is_some(),
        };
        meets_stored_value
            || objects.get(&object).is_some_and(|held| {
                held.iter().any(|objects| {
                    !objects.padding.opaque.is_empty()
                        && objects
                            .opaque_as_gaps()
                            .may_hold_unwritten(at, width, Some(assumptions))
                })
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

    /// Whether every gap this memory records there lies in a gap of objects
    /// laid out as `padding` from `start` on: a member's padding is padding of
    /// the struct it is in.
    pub(in crate::kernel) fn padding_lies_in(
        &self,
        start: &Address,
        padding: &ObjectPadding,
    ) -> bool {
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_none_or(|held| held.iter().all(|objects| objects.lies_in(start, padding)))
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

    /// [`Self::write_padding`] for a store, under each name the facts give its
    /// address: a call may have opened the objects through an equal pointer.
    pub(super) fn write_padding_under_every_name(
        &mut self,
        pointer: &Address,
        width: u32,
        assumptions: &PureFactContext,
    ) {
        if self.heap.padded_objects.is_empty() {
            return;
        }
        // With no pointer stated, a local's fixed bytes have their own name
        // alone. A write missed here only leaves its byte refused.
        if pointer.base.is_local_block()
            && pointer.offset.as_const().is_some()
            && !assumptions.equality_graph.has_stated_pointers()
        {
            return self.write_padding(pointer, width);
        }
        for name in crate::kernel::functions::padded_object_spellings(self, pointer, assumptions) {
            self.write_padding(&name, width);
        }
    }

    /// The same for a clause that returns the `width` bytes at `start`
    /// written, as `memset` returns a struct a call was lent before.
    pub(in crate::kernel) fn with_padding_written_under_every_name(
        mut self,
        start: &Address,
        width: u32,
        assumptions: &PureFactContext,
    ) -> Self {
        if self.heap.padded_objects.is_empty() {
            return self;
        }
        let base = intern_derivation_base(&mut self);
        let before = self.heap.clone();
        self.write_padding_under_every_name(start, width, assumptions);
        if !Arc::ptr_eq(&before, &self.heap) {
            record_memory_derivation(&mut self, MemoryDerivation::CellObserved { base });
        }
        self
    }

    /// Whether one record holds every object of `range`. One without a count
    /// goes on past any end, so the range may start at any object of it.
    pub(in crate::kernel) fn names_padded_objects_as(&self, range: &MemoryRange) -> bool {
        let start = range.start_pointer();
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_some_and(|held| {
                held.iter().any(|held| match held.count {
                    Some(count) => {
                        held.start == start
                            && held
                                .padding
                                .count_in(range)
                                .is_some_and(|objects| objects <= count)
                    }
                    None => {
                        held.constant_offset(&start).is_none_or(|at| at >= 0)
                            && held.placed(&start, None).is_some_and(|(low, high)| {
                                low == high && low % i64::from(held.padding.stride) == 0
                            })
                    }
                })
            })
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

    /// The padded objects held differently than in `earlier`, by the key of
    /// each: the ones a loop body opened, wrote or left unwritten.
    pub(in crate::kernel) fn padded_objects_changed_since<'a>(
        &'a self,
        earlier: &'a Self,
    ) -> impl Iterator<Item = &'a PaddedObjects> + 'a {
        let (before, after) = (&earlier.heap.padded_objects, &self.heap.padded_objects);
        before
            .diff(after)
            .filter_map(|change| {
                crate::instrumentation::record_deterministic_work(1);
                after.get(change.key())
            })
            .flat_map(|held| held.iter())
    }

    /// The objects that hold values whose bytes Click does not know, those as
    /// gaps, where `earlier` may not say so already.
    pub(in crate::kernel) fn unknown_values_since<'a>(
        &'a self,
        earlier: &'a Self,
        assumptions: &'a PureFactContext,
    ) -> impl Iterator<Item = PaddedObjects> + 'a {
        self.padded_objects_changed_since(earlier)
            .filter(|objects| !objects.padding.opaque.is_empty())
            .filter(move |objects| {
                let held = earlier
                    .heap
                    .padded_objects
                    .get(&objects.start.object_base());
                let is_held = held.is_some_and(|held| {
                    held.iter().any(|held| {
                        (held.start == objects.start
                            && held.count == objects.count
                            && held.padding.stride == objects.padding.stride
                            && held.padding.opaque == objects.padding.opaque
                            && held.padding.unsized_object == objects.padding.unsized_object)
                            || matches!(
                                objects.padding.unsized_object,
                                Some(UnsizedObject::Value(parameter))
                                    if held.hold_unsized_value(&objects.start, parameter)
                            )
                    })
                });
                // One value, each byte of which the earlier state asks about.
                let is_met = || {
                    objects.count == Some(1)
                        && objects.padding.opaque.iter().all(|&(offset, length)| {
                            (offset..offset + length).all(|byte| {
                                crate::instrumentation::record_deterministic_work(1);
                                let at = objects.start.offset_by_bytes(byte);
                                earlier.may_meet_opaque_value(&at, 1, assumptions)
                            })
                        })
                };
                !is_held && !is_met()
            })
            .map(PaddedObjects::opaque_as_gaps)
    }

    /// Whether the memory names padded objects under `start` that line up with
    /// `objects` and have had nothing written to their padding.
    pub(in crate::kernel) fn leaves_padding_of_unwritten(
        &self,
        start: &Address,
        objects: &PaddedObjects,
    ) -> bool {
        self.heap
            .padded_objects
            .get(&start.object_base())
            .is_some_and(|held| held.iter().all(|held| held.written.is_empty()))
            && self.padding_lines_up(start, &objects.padding)
    }
}

impl PaddedObjects {
    /// The padding bytes still unwritten in the `bytes` bytes `offset` bytes
    /// from the start, as offsets from it. `None` when they cannot be listed.
    pub(in crate::kernel) fn unwritten_bytes_in(
        &self,
        offset: i64,
        bytes: u32,
    ) -> Option<impl Iterator<Item = i64> + '_> {
        Some(
            self.gaps_in(offset, bytes)?
                .filter(|&(start, end)| !self.written_over(start, end))
                .flat_map(|(start, end)| start..end)
                .filter(|&byte| !self.written_over(byte, byte + 1)),
        )
    }
}

#[cfg(test)]
#[path = "object_padding_tests.rs"]
mod tests;
