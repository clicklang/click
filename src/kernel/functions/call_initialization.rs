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

/// Bind the enclosing contract's exact writable raw inputs at proof entry.
/// An unwritten-object marker may extend beyond a declared range, so it
/// cannot confer permission to discard initialization. Helpers run under
/// the outer permission and cannot add to it.
pub(in crate::kernel) fn bind_raw_outputs(
    environment: &mut ExecutionEnvironment,
    interface: &FunctionContractInterface,
    entry_state: &ExecutionState,
) {
    let Some(proof) = environment.proved_function.as_mut() else {
        return;
    };
    let assumptions = PureFactContext::new();
    let mut budget = ExecutionBudget::beside_live_state();
    for &index in &interface.resource_transfer_rule.raw_outputs {
        let resource = &interface.resource_requires()[index];
        if resource.guard().is_none()
            && resource
                .memory_segment()
                .is_some_and(|segment| segment.guard().is_none())
            && let Ok(Ok(fact)) =
                evaluate_function_resource_spec(entry_state, resource, &assumptions, &mut budget)
            && let Some(range) = fact.memory_own_range()
        {
            proof.raw_outputs.insert(range.clone());
        }
    }
}

/// The function being proved permits loss of initialization on this
/// exact range, and it has no intervening initialization to invalidate.
fn unwritten_output(
    environment: &ExecutionEnvironment,
    memory: &SymbolicMemory,
    range: &MemoryRange,
) -> bool {
    environment
        .proved_function
        .as_ref()
        .is_some_and(|proof| proof.raw_outputs.contains(range) && memory.is_unwritten_input(range))
}

/// A raw view together with a raw mutable borrow allows an implementation
/// to overwrite initialized bytes with unwritten ones. A weaker summary
/// can hide the origin of those bytes. Explicit postconditions may establish
/// initialization again. Ordinary writers preserve prior initialization.
pub(super) fn borrowed_outputs(
    state: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &VerifiedCallArguments,
    borrowed: &[CheckedResourceFact],
    environment: &ExecutionEnvironment,
    assumptions: &PureFactContext,
) -> Result<Option<CallInitialization>, RuntimeError> {
    if let Some(effect) = interface.representation_copy {
        return representation_copy_initialization(
            state,
            values
                .native_values()
                .expect("copy needs two pointer arguments"),
            effect,
            borrowed,
            environment,
            assumptions,
        );
    }
    let memory = state.memory();
    let raw_outputs = &interface.resource_transfer_rule.raw_outputs;
    if raw_outputs.is_empty() {
        return Ok(None);
    }
    let mut forgotten = Vec::new();
    for input in borrowed {
        let Some((index, range)) = input.memory_section() else {
            continue;
        };
        if !raw_outputs.contains(&index) {
            continue;
        }
        let start = assumptions
            .equality_graph
            .storage_address(&range.start_pointer());
        let bytes = range.constant_byte_count();
        if bytes == Some(0) || unwritten_output(environment, memory, range) {
            continue;
        }
        let refusal = || {
            RuntimeError::FunctionContract(
            "a raw output may discard initialization and needs an exact writable range or an unwritten destination".into(),
        )
        };
        if !start.base.is_local_block() && !matches!(start.base, AddressBase::Heap(_)) {
            return Err(refusal());
        }
        let offset = start.offset.as_const().ok_or_else(refusal)?;
        let bytes = bytes
            .or_else(|| {
                let extent = memory
                    .block_allocation_size(&start.base)?
                    .constant_bytes()?;
                u32::try_from(i64::from(extent).checked_sub(offset)?).ok()
            })
            .ok_or_else(refusal)?;
        offset.checked_add(i64::from(bytes)).ok_or_else(refusal)?;
        forgotten.push((start, bytes));
    }
    Ok((!forgotten.is_empty()).then_some(CallInitialization::Forget(forgotten)))
}

/// A source with every copied byte written initializes a local destination,
/// whose declaration fixes the type its bytes are read at.
/// Another source that counts as initialized lets an ordinary call transition
/// keep old destination initialization. Otherwise the transition replaces it
/// using the exact copied span. Unknown placement cannot establish that rule.
fn representation_copy_initialization(
    state: &ExecutionState,
    values: &[ProgramValue],
    effect: RepresentationCopyEffect,
    inputs: &[CheckedResourceFact],
    environment: &ExecutionEnvironment,
    assumptions: &PureFactContext,
) -> Result<Option<CallInitialization>, RuntimeError> {
    let memory = state.memory();
    let refusal = || {
        RuntimeError::FunctionContract("representation copy with a possibly uninitialized source needs an exact raw output or a known span in automatic or heap storage".into())
    };
    let (destination, source, count) =
        representation_copy_arguments(values, effect).ok_or_else(refusal)?;
    let bytes = constant_representation_copy_count(count);
    if bytes == Some(0) {
        return Ok(None);
    }
    // A representation copy cannot establish that arbitrary source
    // bytes represent a valid Boolean. A zero-byte copy above writes none.
    if memory.has_boolean_cell_type(destination) {
        return Err(RuntimeError::TypeMismatch);
    }
    // Ask for evidence of each byte. A source with no initialization history
    // counts as initialized below, but its padding may never have been written.
    // Heap storage has no declared type: it takes the source's (C11 6.5p6), so
    // copied bytes alone do not make a typed read of it valid.
    if destination.base.is_local_block()
        && let Some(bytes) = bytes.and_then(|bytes| u32::try_from(bytes).ok())
        && destination
            .offset
            .as_const()
            .and_then(|start| start.checked_add(i64::from(bytes)))
            .is_some()
        && bytes_are_initialized(memory, &state.memory_point(), source, bytes, 1, assumptions)
    {
        return Ok(Some(CallInitialization::Written {
            destination: destination.clone(),
            bytes,
        }));
    }
    // A plain view already has an input initialization obligation.
    let Some(source_index) = effect.raw_source_input else {
        return Ok(None);
    };
    let source_view = inputs
        .get(source_index)
        .filter(|input| input.section_index == Some(source_index) && input.fact.is_view())
        .and_then(|input| input.fact.memory_range())
        .ok_or_else(refusal)?;
    if representation_copy_source_is_initialized(
        memory,
        &state.memory_point(),
        source_view,
        assumptions,
    ) {
        return Ok(None);
    }
    // No initialization can be lost when the entire destination is
    // already tracked as possibly unwritten and has no recorded writes.
    // In particular, a symbolic raw view can be copied to raw storage.
    if let Some(range) = inputs
        .get(effect.destination_input)
        .filter(|input| input.section_index == Some(effect.destination_input))
        .and_then(|input| input.fact.memory_own_range())
        && unwritten_output(environment, memory, range)
    {
        return Ok(None);
    }
    if !destination.base.is_local_block() && !matches!(destination.base, AddressBase::Heap(_)) {
        return Err(refusal());
    }
    let bytes = bytes
        .and_then(|bytes| u32::try_from(bytes).ok())
        .ok_or_else(refusal)?;
    for address in [source, destination] {
        address
            .offset
            .as_const()
            .and_then(|start| start.checked_add(i64::from(bytes)))
            .ok_or_else(refusal)?;
    }
    Ok(Some(CallInitialization::Copy(RepresentationCopyRange {
        destination: destination.clone(),
        source: source.clone(),
        bytes,
    })))
}

/// Check plain memory inputs, deferring symbolic byte ranges to a checked
/// proof obligation when their initialization records are insufficient.
pub(super) fn call_input_initialization<'a>(
    state: &ExecutionState,
    caller: Option<&ResourceContext>,
    interface: &FunctionContractInterface,
    inputs: impl Iterator<Item = &'a CheckedResourceFact>,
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
            assumptions,
            Asked::Lent(caller),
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
    check_range_initialization(
        memory,
        point,
        range,
        value_runs,
        assumptions,
        Asked::Lent(None),
    )
}

/// The same for a range a function hands back at `state`. What it owns there
/// or owned at `entry` tells unwritten memory of another block apart from it.
pub fn returned_range_is_initialized(
    entry: &ExecutionState,
    state: &ExecutionState,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
) -> bool {
    check_range_initialization(
        state.memory(),
        &state.memory_point(),
        range,
        value_runs,
        assumptions,
        Asked::Returned([state.resources(), entry.resources()]),
    ) || range_is_stated_written(state, range, assumptions)
}

/// Whether a stated fact says every byte of a range of unknown length was
/// written, as a call that returned the range written says. One lookup of the
/// fact in the spelling that call or a proof gives it.
fn range_is_stated_written(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    range.element_width() == 1
        && range.constant_byte_count().is_none()
        && assumptions.proves_exact(
            &crate::kernel::api::contract_certification::input_initialization::initialized_scalar_range_fact(
                state,
                range,
                ProgramType::UInt8,
            ),
        )
}

/// What a range is asked about for.
#[derive(Clone, Copy)]
enum Asked<'a> {
    /// A call's input, with what the caller holds where that is known.
    Lent(Option<&'a ResourceContext>),
    /// Handed back by a function that holds the first resources and held the
    /// second at its entry.
    Returned([&'a ResourceContext; 2]),
    /// The source of a copy, unwritten bytes included.
    Copied,
}

/// A copy can turn previously written bytes into unwritten bytes. Before
/// using the ordinary all-initialized call rule, check for unwritten-object
/// markers anywhere the copied span can reach, not just at its opening byte.
fn representation_copy_source_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    check_range_initialization(memory, point, range, None, assumptions, Asked::Copied)
}

fn check_range_initialization(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
    asked: Asked<'_>,
) -> bool {
    let start = range.start_pointer();
    let bytes = range.constant_byte_count();
    let tracked_width = if matches!(asked, Asked::Copied) {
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
        let (Some(bytes), Asked::Lent(Some(resources))) = (bytes, asked) else {
            return match asked {
                Asked::Lent(Some(caller)) => {
                    super::unwritten_overlap::input_may_meet_unwritten_object(
                        memory,
                        range,
                        caller,
                        assumptions,
                    )
                }
                // The range question below places the objects of this block.
                _ if bytes.is_none() && start.base == AddressBase::ExternalArgument => {
                    memory.any_unwritten_object_elsewhere(&start.base, |_, _| true)
                }
                _ => memory.may_read_uninitialized_object(&start, tracked_width),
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
    let returned_by = match asked {
        Asked::Returned(held) => Some(held),
        Asked::Lent(_) | Asked::Copied => None,
    };
    let tracked = (start.base.is_local_block() && memory.has_block(&start.base))
        || match asked {
            Asked::Returned(resources) => {
                super::unwritten_overlap::returned_range_may_meet_unwritten_object_elsewhere(
                    memory,
                    resources,
                    range,
                    assumptions,
                )
            }
            Asked::Lent(_) | Asked::Copied => meets_unwritten(),
        }
        || memory.is_uninitialized_heap_address(&start, heap_width, assumptions)
        || super::unwritten_overlap::range_may_meet_unwritten_object(
            memory,
            range,
            returned_by,
            assumptions,
        )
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
            }) || bounded_range_is_initialized(memory, point, range, assumptions, asked)
        }
    }
}

/// A length known only at the call, whose ends the facts bound: the longest
/// range they allow passes, as a call of that constant length would.
fn bounded_range_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    assumptions: &PureFactContext,
    asked: Asked<'_>,
) -> bool {
    let Some((first, end)) = super::unwritten_overlap::byte_bounds(range, assumptions) else {
        return false;
    };
    let length = end.saturating_sub(first);
    if length <= 0 {
        return true;
    }
    // A range's bounds are signed 32-bit indices.
    let Some(length) = i32::try_from(length)
        .ok()
        .and_then(|length| u32::try_from(length).ok())
    else {
        return false;
    };
    let offset = AddressOffset::add(range.base().offset.clone(), AddressOffset::constant(first));
    let longest = MemoryRange::new_with_element_width(
        range.base().with_offset(offset),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(length),
        1,
    );
    check_range_initialization(memory, point, &longest, None, assumptions, asked)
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
