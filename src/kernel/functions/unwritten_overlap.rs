//! Whether a range may hold bytes of an object that is still unwritten.
//!
//! An unwritten object is recorded at the address its clause named, such as
//! `p + n` for `uninitialized(p[n..m])`. A range can meet it without starting
//! in it, and can name it from another index or through an equal pointer. The
//! two are apart only when their offsets from one root pointer prove it;
//! anything undecided counts as meeting.

use super::*;
use crate::kernel::assumptions::{index_comparison, wide_index_comparison};
use crate::kernel::primitives::{ReadAuthority, apart_in_every_element, exact_shifted_range};

/// Whether some byte of `range` may belong to an unwritten object rooted at
/// the pointer that names the range, or at one the facts state equal to it.
/// Objects rooted elsewhere are held by resources of their own.
pub(super) fn range_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    let mut objects = memory
        .unwritten_objects_in_block(&range.base().base)
        .peekable();
    if objects.peek().is_none() {
        return false;
    }
    let bases = base_spellings(range.base(), assumptions);
    objects.any(|(object, size)| object_may_meet(&bases, range, object, size, assumptions))
}

fn object_may_meet(
    bases: &[Address],
    range: &MemoryRange,
    object: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    same_root(bases, object).any(|base| !proven_apart(base, range, object, size, assumptions))
}

/// The parts of the `bytes` at `pointer` that unwritten objects at a known
/// distance from it hold, as offsets and lengths in order, merged.
pub(super) fn unwritten_runs_at(
    memory: &SymbolicMemory,
    pointer: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> Vec<(u32, u32)> {
    let mut runs = Vec::new();
    for base in base_spellings(pointer, assumptions) {
        for (object, size) in memory.unwritten_objects_in_block(&base.base) {
            let Some(at) = object
                .offset_from_base(&base)
                .and_then(|distance| distance.as_const())
            else {
                continue;
            };
            let start = at.clamp(0, i64::from(bytes));
            let end = at
                .saturating_add(i64::from(size))
                .clamp(0, i64::from(bytes));
            if start < end {
                let inside = |place: i64| u32::try_from(place).expect("clamped to the copy");
                runs.push((inside(start), inside(end)));
            }
        }
    }
    runs.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::new();
    for (start, end) in runs {
        match merged.last_mut() {
            Some((from, length)) if start <= *from + *length => {
                *length = (*length).max(end - *from);
            }
            _ => merged.push((start, end - start)),
        }
    }
    merged
}

/// The spellings that name `object`'s own pointer.
fn same_root<'a>(bases: &'a [Address], object: &Address) -> impl Iterator<Item = &'a Address> {
    bases
        .iter()
        .filter(|base| object.base == base.base && object.object_base() == base.object_base())
}

/// Whether a read of `width` bytes at `pointer` may meet an unwritten object,
/// by the address's own spelling or by what the facts say about it. One walk
/// of the objects; the facts are asked once, when an object needs them.
pub(in crate::kernel) fn read_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    authority: ReadAuthority<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let mut read = None;
    memory.any_unwritten_object_meets(pointer, width, |object, size, by_spelling| {
        // What permits the read may hold none of the object, at any index.
        if i32::try_from(size).is_ok() && authority.is_apart_from(object, size, assumptions) {
            return false;
        }
        let (bases, range) = read.get_or_insert_with(|| {
            let (first, end) = (KernelTerm::int32_literal(0), KernelTerm::int32_literal(1));
            let range = MemoryRange::new_with_element_width(pointer.clone(), &first, &end, width);
            (base_spellings(pointer, assumptions), range)
        });
        // Spellings are equal, so one of them past the object settles it.
        let mut placed = same_root(bases, object).peekable();
        if placed.peek().is_some() {
            return !placed.any(|base| {
                apart_in_every_element(&object.offset, size, &base.offset, width)
                    || proven_apart(base, range, object, size, assumptions)
            });
        }
        // Contract text that names another pointer only names a value there.
        if authority.is_contract_text {
            return false;
        }
        // Missing an equality is no proof that two pointers differ, so only
        // separate storage keeps the read out. An object of unknown length
        // has no range to show separate.
        if i32::try_from(size).is_err() {
            return by_spelling;
        }
        !separate_from_object(object, size, pointer, width, assumptions)
    })
}

/// Whether the clauses held together, or a stated separation, keep the whole
/// object apart from the whole read.
fn separate_from_object(
    object: &Address,
    size: u32,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    // Looked up by address: this scans no separations held.
    crate::kernel::memory_history::indexed_store_byte_separation_evidence(
        object,
        size,
        pointer,
        width,
        assumptions,
    )
    .is_some()
}

/// Whether the facts place a read at `pointer` in a local or heap block that
/// never had those bytes written. A pointer a call returned has a block of
/// its own, so the storage it names is found only through its other spellings.
pub(in crate::kernel) fn read_meets_unwritten_storage_through_an_alias(
    memory: &SymbolicMemory,
    written: &SymbolicMemory,
    read_point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    let width = value_type.byte_width();
    base_spellings(pointer, assumptions)
        .iter()
        .skip(1)
        .any(|alias| {
            // An exact lookup: proving a containment here could evaluate a
            // read, which would ask this question again.
            memory.written_storage_may_be_uninitialized(alias, width)
                && !written.has_initialized_bytes_under(alias, width, assumptions)
                && !assumptions
                    .has_memory_read_defined_evidence(written, read_point, alias, value_type)
        })
}

/// Whether a stated equality places the cell at `pointer` in storage not known
/// to be written. The cell's own spelling is not asked about.
pub(in crate::kernel) fn cell_is_unwritten_through_an_alias(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    bytes_are_unwritten_through_an_alias(memory, pointer, value_type.byte_width(), assumptions)
        && !assumptions.has_memory_read_defined_evidence(memory, point, pointer, value_type)
}

/// The same for the `width` bytes at `pointer`, whatever `defined` facts say.
pub(in crate::kernel) fn bytes_are_unwritten_through_an_alias(
    memory: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    let spellings = base_spellings(pointer, assumptions);
    spellings.iter().skip(1).any(|alias| {
        memory.written_storage_may_be_uninitialized(alias, width)
            || memory.may_read_uninitialized_object(alias, width)
    }) && !spellings
        .iter()
        .any(|spelling| memory.has_initialized_bytes_under(spelling, width, assumptions))
}

/// Whether the bytes a read takes were written through a pointer the facts
/// make equal to its own.
pub(in crate::kernel) fn bytes_are_written_through_an_alias(
    written: &SymbolicMemory,
    pointer: &Address,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    base_spellings(pointer, assumptions)
        .iter()
        .skip(1)
        .any(|alias| written.has_initialized_bytes_under(alias, width, assumptions))
}

/// Every spelling of `base` that a chain of exact equalities reaches, about
/// the pointer itself or the one it was computed from. Each link is one
/// indexed lookup, and each root pointer is visited once, so facts that
/// contradict each other cannot extend the chain without end.
pub(super) fn base_spellings(base: &Address, assumptions: &PureFactContext) -> Vec<Address> {
    let mut spellings = vec![base.clone()];
    let mut roots = BTreeSet::from([base.object_base()]);
    let mut next = 0;
    while let Some(pointer) = spellings.get(next).cloned() {
        crate::instrumentation::record_deterministic_work(1);
        next += 1;
        let root = pointer.object_base();
        let displacement = pointer.offset_from_base(&root);
        let through_root = displacement.into_iter().flat_map(|displacement| {
            assumptions.exact_pointer_aliases(&root).map(move |alias| {
                let offset = AddressOffset::add(alias.offset.clone(), displacement.clone());
                alias.with_offset(offset)
            })
        });
        for alias in assumptions
            .exact_pointer_aliases(&pointer)
            .cloned()
            .chain(through_root)
        {
            if roots.insert(alias.object_base()) {
                spellings.push(alias);
            }
        }
    }
    spellings
}

/// Whether the facts place all of `range` before `object` or after it.
fn proven_apart(
    base: &Address,
    range: &MemoryRange,
    object: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    let width = range.element_width();
    let delta = object.offset_from_base(base);
    if let (Some(object_start), Some(first), Some(last)) = (
        delta.and_then(|delta| delta.as_const()),
        range.signed_constant_start(),
        range.signed_constant_end(),
    ) {
        let bytes = |index: i64| index.checked_mul(i64::from(width));
        return bytes(last).is_some_and(|last| last <= object_start)
            || bytes(first)
                .is_some_and(|first| object_start.saturating_add(i64::from(size)) <= first);
    }
    let holds = |order: StoredConditionTerm| {
        assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
    };
    if range.has_wide_bounds() {
        // Placed only from its own base: no 32-bit reading of a displacement
        // takes part.
        let start = object.shared_wide_element_index_from_base(base, width);
        return start.is_some_and(|start| {
            let end = range.retained_bounds().1.operand_view();
            holds(wide_index_comparison(
                CompareRelation::LessEqual,
                end,
                start.operand_view(),
            ))
        });
    }
    let root = base.object_base();
    let index = |at: &Address| at.shared_element_index_from_base_with_width(&root, width);
    let (Some(base), Some(start)) = (index(base), index(object)) else {
        return false;
    };
    let shifted = |index: &SharedMachineIntegerTerm, bounds: [MachineOperandView<'_>; 2]| {
        exact_shifted_range(index.operand_view(), bounds, assumptions)
    };
    let at_most = |left: &SharedMachineIntegerTerm, right: &SharedMachineIntegerTerm| {
        let (left, right) = (left.operand_view(), right.operand_view());
        holds(index_comparison(CompareRelation::LessEqual, left, right))
    };
    let Some([first, end]) = shifted(&base, [range.start_operand(), range.end_operand()]) else {
        return false;
    };
    if at_most(&end, &start) {
        return true;
    }
    // An object of unknown length runs to the end of its block.
    if size == SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN || width == 0 {
        return false;
    }
    let length = u128::from(size.div_ceil(width));
    let [zero, length] = [0, length]
        .map(|value| SharedMachineIntegerTerm::literal(MachineIntegerType::Int32, value));
    shifted(&start, [zero.operand_view(), length.operand_view()])
        .is_some_and(|[_, end]| at_most(&end, &first))
}
