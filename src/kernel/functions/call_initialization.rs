//! A contract's plain memory clause holds initialized bytes.
//!
//! `owns p[a..b]`, `views p[a..b]`, and `consumes p[a..b]` say the callee may
//! read the range: its proof starts with those bytes initialized. A caller
//! that supplies storage with an initialization history (an automatic object,
//! fresh `malloc` storage, a range it holds as `uninitialized(...)`) must have
//! initialized every byte first. A callee that writes the range before it
//! reads it holds it as `uninitialized(p[a..b])` instead, which this check
//! skips. SymbolicMemory with no initialization history, such as the caller's own
//! input ranges, is initialized by its own contract.

use super::*;

/// A range wider than this many elements is decided by its initialization
/// record alone: per-element `defined` evidence is looked up only for ranges
/// this small, so the work stays proportional to the clause, not to a large
/// array.
pub(super) const DEFINED_EVIDENCE_ELEMENT_LIMIT: u32 = 4096;

/// Check plain memory inputs, deferring symbolic byte ranges to a checked
/// proof obligation when their initialization records are insufficient.
/// A recognized byte copy's source is exempt: the
/// copy carries each byte's initialization across, as C allows for the
/// indeterminate bytes of an object representation.
pub(super) fn call_input_initialization<'a>(
    state: &ExecutionState,
    caller: Option<&ResourceContext>,
    interface: &FunctionContractInterface,
    inputs: impl Iterator<Item = &'a CheckedResourceFact>,
    representation_copy: bool,
    assumptions: &PureFactContext,
    can_name_symbolic_range: bool,
) -> Result<Vec<(usize, Proposition, String)>, String> {
    let requires = interface.resource_requires();
    // A constructor, or a function that constructs its result in place, runs
    // on raw storage: its proof starts with the object unwritten, so the
    // clauses naming that object claim nothing about it.
    let constructed = interface
        .construction_parameter()
        .and_then(|(index, _)| interface.parameters().get(index))
        .map(ProgramParameter::binding_name)
        .or_else(|| {
            (interface.aggregate_return_mode() == AggregateReturnMode::Construction)
                .then_some(&crate::kernel::CONTRACT_RESULT)
        });
    let mut unresolved = Vec::new();
    for input in inputs {
        let Resource::Memory(range) = input.fact.resource() else {
            continue;
        };
        let segment = input
            .section_index
            .and_then(|index| requires.get(index))
            .and_then(|spec| spec.term().memory_segment());
        if segment.is_some_and(MemorySegment::is_uninitialized)
            || (representation_copy && input.fact.is_view())
            || segment
                .zip(constructed)
                .is_some_and(|(segment, constructed)| {
                    root_parameter(&segment.base) == Some(constructed)
                })
        {
            continue;
        }
        if check_range_initialization(
            state.memory(),
            &state.memory_point(),
            range,
            segment.and_then(MemorySegment::value_runs),
            caller,
            assumptions,
            false,
        ) {
            continue;
        }
        let clause = match input.clause_position {
            Some((index, total)) => resource_clause_position_note(index, total),
            None => "a memory clause".to_string(),
        };
        let message = format!(
            "{clause} holds its range as initialized, but the caller has not initialized every byte of it; a callee that writes the range before reading it holds it as `uninitialized(...)`"
        );
        if can_name_symbolic_range
            && range.has_wide_bounds()
            && let Some(index) = input.section_index
            && let Some(segment) = segment
            && crate::kernel::eval::program_expression_pointee_type(state, &segment.base)
                == Some(ProgramType::UInt8)
            && let Some(requirement) =
                crate::kernel::api::contract_certification::input_initialization::initialized_input_range_fact(
                    state, interface, segment, range,
                )?
        {
            unresolved.push((index, requirement, message));
            continue;
        }
        return Err(message);
    }
    Ok(unresolved)
}

/// The parameter a segment's address is computed from.
fn root_parameter(expression: &ProgramExpression) -> Option<&BindingName> {
    match expression {
        ProgramExpression::Variable(name) => Some(name),
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. }
        | ProgramExpression::AddressOf(pointer)
        | ProgramExpression::CheckedObjectAddress(_, pointer)
        | ProgramExpression::Add(pointer, _)
        | ProgramExpression::Subtract(pointer, _) => root_parameter(pointer),
        _ => None,
    }
}

/// Whether every byte of `range` that holds a value is initialized in
/// `memory`; see the module comment.
pub fn memory_range_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
) -> bool {
    check_range_initialization(memory, point, range, value_runs, None, assumptions, false)
}

/// A copy can turn previously written bytes into unwritten bytes. Before
/// using the ordinary all-initialized call rule, check for unwritten-object
/// markers anywhere the copied span can reach, not just at its opening byte.
pub(super) fn representation_copy_source_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    check_range_initialization(memory, point, range, None, None, assumptions, true)
}

fn check_range_initialization(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    caller: Option<&ResourceContext>,
    assumptions: &PureFactContext,
    check_whole_span: bool,
) -> bool {
    let start = range.start_pointer();
    let bytes = range.constant_byte_count();
    let tracked_width = if check_whole_span {
        bytes.unwrap_or(u32::MAX)
    } else {
        1
    };
    // `realloc` grows a zeroed block by unwritten bytes, so a range that starts
    // in the zeroed prefix may still end past it.
    let heap_width = bytes.unwrap_or_else(|| {
        let offset = start
            .offset
            .as_const()
            .and_then(|at| u32::try_from(at).ok());
        u32::MAX - offset.unwrap_or(0)
    });
    // A call's input is apart from unwritten bytes as a read of it would be:
    // by the caller's clause that supplies it.
    let meets_unwritten = || {
        let (Some(bytes), Some(resources)) = (bytes, caller) else {
            return match caller {
                Some(caller) => super::unwritten_overlap::input_may_meet_unwritten_object(
                    memory,
                    range,
                    caller,
                    assumptions,
                ),
                None => memory.may_read_uninitialized_object(&start, tracked_width),
            };
        };
        let meets = |&(offset, length): &(u32, u32)| {
            let at = start.offset_by_bytes(offset);
            let authority = resources.designated_memory_read(&at, None, length, assumptions);
            super::unwritten_overlap::read_may_meet_unwritten_object(
                memory,
                &at,
                length,
                authority,
                assumptions,
            )
        };
        // The fields are asked one by one only when the whole may meet some.
        bytes != 0
            && memory.has_unwritten_objects()
            && meets(&(0, bytes))
            && value_runs.is_none_or(|runs| runs.iter().any(meets))
    };
    let tracked = (start.base.is_local_block() && memory.has_block(&start.base))
        || meets_unwritten()
        || memory.is_uninitialized_heap_address(&start, heap_width, assumptions)
        || super::unwritten_overlap::range_may_meet_unwritten_object(memory, range, assumptions)
        || super::unwritten_overlap::base_spellings(&start, assumptions)
            .iter()
            .skip(1)
            .any(|alias| {
                // The question above placed the objects of the range's block.
                memory.written_block_may_be_uninitialized(alias, heap_width)
                    || (alias.base != start.base
                        && memory.written_storage_may_be_uninitialized(alias, heap_width))
            });
    if !tracked || (bytes.is_none() && super::unwritten_overlap::is_empty(range, assumptions)) {
        return true;
    }
    let width = range.element_width();
    match (bytes, value_runs) {
        (Some(0), _) => true,
        // Only the bytes that hold values: padding holds nothing to
        // initialize.
        (Some(bytes), Some(runs)) => runs.iter().all(|&(offset, length)| {
            offset.checked_add(length).is_none_or(|end| end > bytes)
                || bytes_are_initialized(
                    memory,
                    point,
                    &start.offset_by_bytes(offset),
                    length,
                    length,
                    assumptions,
                )
        }),
        (Some(bytes), None) => {
            bytes_are_initialized(memory, point, &start, bytes, width, assumptions)
        }
        // A length known only at the call: every byte from the start to the
        // end of a constant-size object covers it.
        (None, _) => {
            (match (
                start.offset.as_const(),
                memory.block_allocation_size(&start.base),
            ) {
                (Some(offset), Some(size)) => size
                    .constant_bytes()
                    .and_then(|size| u32::try_from(i64::from(size) - offset).ok())
                    .is_some_and(|rest| {
                        rest == 0 || memory.has_initialized_bytes_under(&start, rest, assumptions)
                    }),
                _ => false,
            }) || bounded_range_is_initialized(
                memory,
                point,
                range,
                caller,
                assumptions,
                check_whole_span,
            )
        }
    }
}

/// The longest range of bounded length whose bytes are asked about one by one.
const BOUNDED_RANGE_BYTE_LIMIT: i64 = 64;

/// A length known only at the call, whose ends the facts bound: the longest
/// range they allow passes, as a call of that constant length would, or each
/// of its bytes does. Some bytes may be written and others held apart from the
/// unwritten ones, which no one question covers.
fn bounded_range_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    caller: Option<&ResourceContext>,
    assumptions: &PureFactContext,
    check_whole_span: bool,
) -> bool {
    let Some((first, end)) = super::unwritten_overlap::byte_bounds(range, assumptions) else {
        return false;
    };
    let passes = |at: i64, bytes: i64| {
        // A range's bounds are signed 32-bit indices.
        let Some(bytes) = i32::try_from(bytes)
            .ok()
            .and_then(|bytes| u32::try_from(bytes).ok())
        else {
            return false;
        };
        let offset = AddressOffset::add(range.base().offset.clone(), AddressOffset::constant(at));
        let (zero, bytes) = (
            KernelTerm::int32_literal(0),
            KernelTerm::int32_literal(bytes),
        );
        let part =
            MemoryRange::new_with_element_width(range.base().with_offset(offset), &zero, &bytes, 1);
        check_range_initialization(
            memory,
            point,
            &part,
            None,
            caller,
            assumptions,
            check_whole_span,
        )
    };
    let length = end.saturating_sub(first);
    length <= 0
        || passes(first, length)
        || (2..=BOUNDED_RANGE_BYTE_LIMIT).contains(&length) && (first..end).all(|at| passes(at, 1))
}

/// The bytes written, or each `width`-byte element of them written or
/// `defined` by a fact such as a callee's `ensures defined(p[k])`.
fn bytes_are_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    start: &Address,
    bytes: u32,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    written(memory, start, bytes, assumptions)
        || elements_are_initialized(memory, point, start, bytes, width, assumptions)
}

/// The initialization record covers the bytes, or a cell cached at exactly
/// this address does: a cell is evidence its bytes were written. Bytes an
/// allocation zeroed count too. Bytes written through an equal pointer are the
/// same bytes, so those spellings are asked when this one holds no record.
fn written(
    memory: &SymbolicMemory,
    start: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    let written_at = |start: &Address| {
        memory.has_initialized_bytes_under(start, bytes, assumptions)
            || memory
                .known_value(start)
                .is_some_and(|value| value.byte_width() >= bytes)
            || memory.is_zeroed_heap_address(start, bytes, assumptions)
    };
    written_at(start)
        || super::unwritten_overlap::base_spellings(start, assumptions)
            .iter()
            .skip(1)
            .any(written_at)
}

/// Each element written, or `defined` by a fact such as a callee's
/// `ensures defined(p[k])`.
fn elements_are_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    start: &Address,
    bytes: u32,
    width: u32,
    assumptions: &PureFactContext,
) -> bool {
    if width == 0 || !bytes.is_multiple_of(width) || bytes / width > DEFINED_EVIDENCE_ELEMENT_LIMIT
    {
        return false;
    }
    (0..bytes / width).all(|index| {
        let element = start.offset_by_bytes(index * width);
        let names = || super::unwritten_overlap::base_spellings(&element, assumptions);
        written(memory, &element, width, assumptions)
            || super::unwritten_overlap::bytes_are_written(memory, &names(), width, assumptions)
            || element_types_of_width(width).iter().any(|value_type| {
                assumptions.has_memory_read_defined_evidence(memory, point, &element, *value_type)
            })
    })
}

/// Whether a copy of the whole object at `source` reads a value nothing wrote,
/// where only the facts show it: they state another pointer equal to `source`,
/// or place it in an unwritten range. The copy's own check asks about the
/// address as written. Padding holds no value, and a union needs one member.
pub(super) fn aggregate_copy_meets_unwritten_storage(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    source: &Address,
    layout: &AggregateLayout,
    resources: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> bool {
    use super::unwritten_overlap::{base_spellings, read_may_meet_unwritten_object};
    let aliases = base_spellings(source, assumptions);
    let is_contract_text = assumptions.should_allow_symbolic_contract_loads()
        && !assumptions.should_require_owned_expression_loads();
    let authority = |at: &Address, bytes: u32| match resources {
        _ if !memory.has_unwritten_objects() => false.into(),
        _ if is_contract_text => ReadAuthority::contract_text(),
        Some(resources) => resources.designated_memory_read(at, None, bytes, assumptions),
        None => false.into(),
    };
    let tracked = |offset: LayoutOffset, bytes: u32| {
        let at = source.offset_by_layout(offset);
        aliases.iter().skip(1).any(|alias| {
            memory.written_storage_may_be_uninitialized(&alias.offset_by_layout(offset), bytes)
        }) || read_may_meet_unwritten_object(memory, &at, bytes, authority(&at, bytes), assumptions)
    };
    // One question for the whole object settles nearly every copy.
    if let LayoutSize::Bytes(size) = layout.size()
        && !tracked(LayoutOffset::Bytes(0), size)
    {
        return false;
    }
    let unwritten = |offset: LayoutOffset, value_type: ProgramType| {
        let (element, count) = value_type.flat_array_parts().unwrap_or((value_type, 1));
        let (start, width) = (source.offset_by_layout(offset), element.byte_width());
        element.is_value()
            && !bytes_are_initialized(memory, point, &start, width * count, width, assumptions)
            && !(count == 1
                && assumptions.has_memory_read_defined_evidence(memory, point, &start, element))
            // Asked last: it walks the unwritten objects.
            && tracked(offset, width * count)
    };
    layout
        .fields()
        .iter()
        .any(|field| unwritten(field.offset(), field.program_type()))
        || layout.unions().iter().any(|union| {
            !union.fields().is_empty()
                && union.fields().iter().all(|field| {
                    let offset = union.offset_bytes() + field.offset_bytes();
                    unwritten(LayoutOffset::Bytes(offset), field.program_type())
                })
        })
}

/// The scalar types a `defined(p[k])` fact of this element width may name.
fn element_types_of_width(width: u32) -> &'static [ProgramType] {
    match width {
        1 => &[ProgramType::UInt8, ProgramType::Int8],
        2 => &[ProgramType::UInt16, ProgramType::Int16],
        4 => &[ProgramType::Int32, ProgramType::UInt32],
        8 => &[ProgramType::Int64, ProgramType::UInt64],
        _ => &[],
    }
}
