//! Whether a range may hold bytes of an object that is still unwritten.
//!
//! An unwritten object is recorded at the address its clause named, such as
//! `p + n` for `uninitialized(p[n..m])`. A range can meet it without starting
//! in it, and can name it from another index or through an equal pointer. The
//! two are apart only when their offsets from one root pointer prove it;
//! anything undecided counts as meeting.

use super::*;
use crate::kernel::assumptions::{index_comparison, wide_index_comparison};
use crate::kernel::primitives::{ReadAuthority, exact_shifted_range};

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
            return !placed.any(|base| proven_apart(base, range, object, size, assumptions));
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

/// The same for a range of unknown length lent to a call, by the clause that
/// covers all of it.
pub(super) fn input_may_meet_unwritten_object(
    memory: &SymbolicMemory,
    range: &MemoryRange,
    caller: &ResourceContext,
    assumptions: &PureFactContext,
) -> bool {
    let start = range.start_pointer();
    let mut lent = None;
    memory.any_unwritten_object_meets(&start, 1, |object, size, by_spelling| {
        // An object of unknown length has no range to show separate.
        if i32::try_from(size).is_err() {
            return by_spelling;
        }
        let (bases, authority) = lent.get_or_insert_with(|| {
            (
                base_spellings(range.base(), assumptions),
                caller.designated_input(range, assumptions),
            )
        });
        if authority.is_apart_from(object, size, assumptions) {
            return false;
        }
        // Spellings are equal, so one of them past the object settles it.
        !same_root(bases, object).any(|base| proven_apart(base, range, object, size, assumptions))
    })
}

/// Whether the facts leave `range` no byte.
pub(super) fn is_empty(range: &MemoryRange, assumptions: &PureFactContext) -> bool {
    let (start, end) = range.retained_bounds();
    let (start, end) = (start.operand_view(), end.operand_view());
    let order = if range.has_wide_bounds() {
        wide_index_comparison(CompareRelation::LessEqual, end, start)
    } else {
        index_comparison(CompareRelation::LessEqual, end, start)
    };
    assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
}

/// The bytes from the range's base, `[first, end)`, that hold all of `range`,
/// as the facts bound its two indices. Each index is one keyed lookup.
pub(super) fn byte_bounds(
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    let (start, end) = range.retained_bounds();
    let (start, end) = (start.operand_view(), end.operand_view());
    let (first, last) = if range.has_wide_bounds() {
        let known =
            |index| i64::try_from(assumptions.wide_constant_from_equalities_view(index)?).ok();
        // An unsigned index is at least zero.
        let first = known(start).unwrap_or(0);
        let last =
            known(end).or_else(|| Some(assumptions.unsigned_wide_index_interval_view(end)?.1))?;
        (first, last)
    } else {
        let bounds = |index| match assumptions.signed_constant_known_equal_view(index) {
            Some(value) => Some((value, value)),
            None => assumptions.signed_interval_view(index),
        };
        (bounds(start)?.0, bounds(end)?.1)
    };
    let width = i64::from(range.element_width());
    Some((first.checked_mul(width)?, last.checked_mul(width)?))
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
