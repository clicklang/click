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
    let returned = returned_padding(interface, borrowed, assumptions);
    let with_padding = |rest: Option<CallInitialization>| {
        if returned.is_empty() {
            return rest;
        }
        Some(CallInitialization::Padding {
            objects: returned,
            rest: rest.map(Box::new),
        })
    };
    let raw_outputs = &interface.resource_transfer_rule.raw_outputs;
    if raw_outputs.is_empty() {
        return Ok(with_padding(None));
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
    Ok(with_padding(
        (!forgotten.is_empty()).then_some(CallInitialization::Forget(forgotten)),
    ))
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
    // Asked first: a clause opened since may have left padding unwritten that
    // the initialization record still holds.
    let input = |index: usize| {
        let input = inputs.get(index)?;
        (input.section_index == Some(index)).then_some(&input.fact)
    };
    let whole_source;
    let raw_source = RawCopySource {
        // A plain view already has an input initialization obligation.
        raw: effect.source != RepresentationCopySource::Initialized,
        view: match effect.source {
            RepresentationCopySource::Initialized => None,
            RepresentationCopySource::RawView(index) => input(index)
                .filter(|fact| fact.is_view())
                .and_then(ResourceFact::memory_range),
            // The destination's own clause has the source's length.
            RepresentationCopySource::RawInParts => {
                whole_source = input(effect.destination_input)
                    .and_then(ResourceFact::memory_own_range)
                    .map(|range| range.with_base(source.clone()));
                whole_source.as_ref()
            }
        },
    };
    if let Some(copied) = copied_padding(state, destination, source, raw_source, bytes, assumptions)
    {
        // Storage held as unwritten claims nothing of the copied bytes.
        if copied.is_none()
            && let Some(range) = inputs
                .get(effect.destination_input)
                .filter(|input| input.section_index == Some(effect.destination_input))
                .and_then(|input| input.fact.memory_own_range())
            && unwritten_output(environment, memory, range)
        {
            return Ok(None);
        }
        return copied.map(Some).ok_or_else(refusal);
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
    // The copy may reach past what was lost, to bytes its source leaves
    // unwritten, so the rest of it is checked before the refill counts.
    let lost = lost_object_a_copy_refills(
        memory,
        &state.memory_point(),
        destination,
        source,
        bytes,
        assumptions,
    );
    let ends_with_lost = lost
        .as_ref()
        .is_some_and(|(_, size)| bytes == Some(i64::from(*size)));
    let refilled = lost.map(|(lost, _)| CallInitialization::Rewritten(lost));
    if ends_with_lost {
        return Ok(refilled);
    }
    if !raw_source.raw {
        return Ok(refilled);
    }
    let source_view = raw_source.view.ok_or_else(refusal)?;
    if representation_copy_source_is_initialized(
        memory,
        &state.memory_point(),
        source_view,
        assumptions,
    ) {
        return Ok(refilled);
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
        return Ok(refilled);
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

/// The object a call lost at `destination` that a copy of `bytes` from `source`
/// writes again, and its size. A borrower owes its caller no more than that:
/// whether a read at the destination's type is valid is another question, so the
/// destination still counts as unwritten here. Bytes copied after the object are
/// not asked about.
pub(in crate::kernel) fn lost_object_a_copy_refills(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    destination: &Address,
    source: &Address,
    bytes: Option<i64>,
    assumptions: &PureFactContext,
) -> Option<(Address, u32)> {
    let lost = assumptions.equality_graph.storage_address(destination);
    let size = memory.bytes_dropped_at(&lost)?;
    (i64::from(size) <= bytes? && every_value_is_written(memory, point, source, size, assumptions))
        .then_some((lost, size))
}

/// The source clause of a copy: whether it lets bytes be unwritten, and the
/// range it views then.
#[derive(Clone, Copy)]
struct RawCopySource<'a> {
    raw: bool,
    view: Option<&'a MemoryRange>,
}

impl RawCopySource<'_> {
    /// Whether every byte counts as written, under each name the facts give
    /// the source: the rule an ordinary copy uses.
    fn is_written(&self, state: &ExecutionState, assumptions: &PureFactContext) -> bool {
        !self.raw
            || self.view.is_some_and(|view| {
                representation_copy_source_is_initialized(
                    state.memory(),
                    &state.memory_point(),
                    view,
                    assumptions,
                )
            })
    }

    /// Whether a byte beside the padding may be unwritten, under any name the
    /// facts give the source.
    fn may_meet_unwritten_storage(
        &self,
        memory: &SymbolicMemory,
        assumptions: &PureFactContext,
    ) -> bool {
        self.raw
            && self.view.is_none_or(|view| {
                may_hold_unwritten_storage(memory, view, None, Asked::Copied, assumptions)
            })
    }
}

/// The effect of a copy whose source holds a clause's padded objects: their
/// padding reaches the destination as unwritten as it is. `None` when the
/// copy meets no such padding on either side. `Some(None)` when the unwritten
/// bytes cannot be placed in the destination, or its own clause holds them
/// written.
fn copied_padding(
    state: &ExecutionState,
    destination: &Address,
    source: &Address,
    raw_source: RawCopySource<'_>,
    bytes: Option<i64>,
    assumptions: &PureFactContext,
) -> Option<Option<CallInitialization>> {
    let memory = state.memory();
    if !memory.has_padded_objects() {
        return None;
    }
    let bytes = bytes.and_then(|bytes| u32::try_from(bytes).ok());
    let width = bytes.unwrap_or(u32::MAX);
    let spellings = super::unwritten_overlap::base_spellings(source, assumptions);
    let mut named = spellings
        .iter()
        .filter(|spelling| memory.may_meet_unwritten_padding(spelling, width, Some(assumptions)));
    let Some(source) = named.next() else {
        // Written bytes over the destination's padding write it, whichever of
        // its names the clause that opened it used.
        let bytes = bytes.filter(|_| {
            super::unwritten_overlap::base_spellings(destination, assumptions)
                .iter()
                .any(|name| memory.names_padded_objects(name))
        })?;
        let written = source.base == AddressBase::ExternalArgument
            && raw_source.is_written(state, assumptions);
        return written.then(|| {
            Some(CallInitialization::WrittenBut {
                destination: destination.clone(),
                bytes,
                unwritten: Vec::new(),
            })
        });
    };
    if raw_source.may_meet_unwritten_storage(memory, assumptions) {
        return Some(None);
    }
    if let Some(bytes) = bytes
        && let Some(unwritten) = memory.unwritten_padding_in(source, bytes)
        && let unwritten = without_defined_bytes(state, source, unwritten, assumptions)
        && unwritten.iter().all(|&(offset, length)| {
            memory.may_leave_unwritten(&destination.offset_by_bytes(offset), length)
        })
    {
        return Some(Some(CallInitialization::WrittenBut {
            destination: destination.clone(),
            bytes,
            unwritten,
        }));
    }
    // A number of whole objects only the facts know. The destination must
    // hold the same objects, or be a local, where the rest can be marked.
    let whole = |padding: &ObjectPadding| {
        memory.padding_lines_up(source, padding)
            && if destination.base.is_local_block() {
                destination.offset.as_const().is_some()
            } else {
                memory.names_padded_objects(destination)
                    && memory.padding_lines_up(destination, padding)
            }
    };
    Some(
        memory
            .padding_at(source)
            .filter(|padding| whole(padding))
            .map(|padding| CallInitialization::Padding {
                objects: vec![(destination.clone(), None, padding.clone())],
                rest: None,
            }),
    )
}

/// The `gaps` from `source` on, less each byte a fact states `defined`, as a
/// callee's `ensures` may. A long gap is kept whole.
fn without_defined_bytes(
    state: &ExecutionState,
    source: &Address,
    gaps: Vec<(u32, u32)>,
    assumptions: &PureFactContext,
) -> Vec<(u32, u32)> {
    const BYTEWISE_LIMIT: u32 = 64;
    if !assumptions.has_memory_read_defined_facts() {
        return gaps;
    }
    let point = state.memory_point();
    let mut left = Vec::with_capacity(gaps.len());
    for (offset, length) in gaps {
        if length > BYTEWISE_LIMIT {
            left.push((offset, length));
            continue;
        }
        for byte in offset..offset + length {
            if !assumptions.has_memory_read_defined_evidence(
                state.memory(),
                &point,
                &source.offset_by_bytes(byte),
                ProgramType::UInt8,
            ) {
                left.push((byte, 1));
            }
        }
    }
    left
}

/// The padded objects a call lends out. Its contract promises their fields
/// back and nothing about their padding.
fn returned_padding(
    interface: &FunctionContractInterface,
    borrowed: &[CheckedResourceFact],
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<u32>, ObjectPadding)> {
    borrowed
        .iter()
        .filter_map(|input| {
            let (index, range) = input.memory_section()?;
            let segment = interface.resource_requires().get(index)?;
            let padding = segment.term().memory_segment()?.padding()?;
            input.fact.memory_own_range()?;
            Some(opened_padding(range, padding, assumptions))
        })
        .flatten()
        .collect()
}

/// The padded objects of a clause that names `range`, at their storage and
/// under every other name the facts give it: a store before may have been
/// recorded, and a read after may be spelled, under any of them.
pub(in crate::kernel) fn opened_padding(
    range: &MemoryRange,
    padding: &ObjectPadding,
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<u32>, ObjectPadding)> {
    let count = padding.count_in(range);
    let start = range.start_pointer();
    let storage = assumptions.equality_graph.storage_address(&start);
    let mut names = super::unwritten_overlap::base_spellings(&start, assumptions);
    names.retain(|name| *name != storage);
    std::iter::once(storage)
        .chain(names)
        .map(|name| (name, count, padding.clone()))
        .collect()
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
        let point = state.memory_point();
        let value_runs = segment.and_then(MemorySegment::value_runs);
        if check_range_initialization(
            state.memory(),
            &point,
            range,
            value_runs,
            assumptions,
            Asked::Lent(caller),
        ) && padding_is_initialized(
            state.memory(),
            &point,
            range,
            value_runs,
            segment.and_then(MemorySegment::padding),
            assumptions,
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
    padding: Option<&ObjectPadding>,
    assumptions: &PureFactContext,
) -> bool {
    check_range_initialization(
        memory,
        point,
        range,
        value_runs,
        assumptions,
        Asked::Lent(None),
    ) && padding_is_initialized(memory, point, range, value_runs, padding, assumptions)
}

/// Whether the padding this proof's own clauses leave open under `range` was
/// written, where the range claims it. A range of the same padded objects
/// claims only their fields.
fn padding_is_initialized(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    padding: Option<&ObjectPadding>,
    assumptions: &PureFactContext,
) -> bool {
    if !memory.has_padded_objects() {
        return true;
    }
    super::unwritten_overlap::base_spellings(&range.start_pointer(), assumptions)
        .iter()
        .filter(|start| memory.names_padded_objects(start))
        .all(|start| {
            if padding.is_some_and(|padding| memory.padding_lies_in(start, padding)) {
                return true;
            }
            let initialized = |start: &Address, bytes: u32| {
                !memory.may_meet_unwritten_padding(start, bytes, Some(assumptions))
                    || memory
                        .unwritten_padding_in(start, bytes)
                        .is_some_and(|gaps| {
                            gaps.iter().all(|&(offset, length)| {
                                let gap = start.offset_by_bytes(offset);
                                (0..length).all(|byte| {
                                    assumptions.has_memory_read_defined_evidence(
                                        memory,
                                        point,
                                        &gap.offset_by_bytes(byte),
                                        ProgramType::UInt8,
                                    )
                                })
                            })
                        })
            };
            match (range.constant_byte_count(), value_runs) {
                (Some(_), Some(runs)) => runs
                    .iter()
                    .all(|&(offset, length)| initialized(&start.offset_by_bytes(offset), length)),
                (bytes, _) => initialized(start, bytes.unwrap_or(u32::MAX)),
            }
        })
}

/// The same for a range a function hands back at `state`. What it owns there
/// or owned at `entry` tells unwritten memory of another block apart from it.
pub fn returned_range_is_initialized(
    entry: &ExecutionState,
    state: &ExecutionState,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    padding: Option<&ObjectPadding>,
    assumptions: &PureFactContext,
) -> bool {
    let point = state.memory_point();
    padding_is_initialized(
        state.memory(),
        &point,
        range,
        value_runs,
        padding,
        assumptions,
    ) && check_range_initialization(
        state.memory(),
        &point,
        range,
        value_runs,
        assumptions,
        Asked::Returned([state.resources(), entry.resources()]),
    )
}

/// Whether memory a function borrows as `uninitialized(...)` comes back with
/// what its caller wrote there. The caller goes on reading that, so bytes a
/// call took away have to be written again. What the function never wrote it
/// may leave unwritten. Asks only about what was dropped since `entry`.
pub fn borrowed_range_keeps_initialization(
    entry: &ExecutionState,
    state: &ExecutionState,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
) -> bool {
    let held = [state.resources(), entry.resources()];
    let asked = Asked::Returned(held);
    let (memory, point) = (state.memory(), state.memory_point());
    let mut lost = memory
        .objects_dropped_since(entry.memory())
        .into_iter()
        .filter(|(object, dropped)| {
            !every_value_is_written(memory, &point, object, dropped.size, assumptions)
        })
        // A call that took `p[0..k]` took nothing of `p[k..n]`.
        .filter(|(_, dropped)| {
            !dropped.range.as_ref().is_some_and(|dropped| {
                super::unwritten_overlap::ends_before(dropped, &range.start_pointer(), assumptions)
            })
        })
        .filter(|(object, dropped)| {
            let dropped = memory.with_only_unwritten_object(object.clone(), dropped.size);
            super::unwritten_overlap::returned_range_may_meet_unwritten_object_elsewhere(
                &dropped,
                held,
                range,
                assumptions,
            ) || super::unwritten_overlap::range_may_meet_unwritten_object(
                &dropped,
                range,
                Some(held),
                assumptions,
            )
        });
    // The padding of a struct written field by field is asked of no one.
    lost.next().is_none() || range_is_written(memory, &point, range, value_runs, assumptions, asked)
}

/// Whether `size` bytes at `object` were all written, value by value. Of bytes a
/// call handed back unwritten it asks whether they were written since: a write
/// that covers an object of unknown length takes it off the record.
fn every_value_is_written(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    object: &Address,
    size: u32,
    assumptions: &PureFactContext,
) -> bool {
    if written(memory, object, size, assumptions) {
        return true;
    }
    if size > DEFINED_EVIDENCE_BYTE_LIMIT {
        return false;
    }
    // A store is evidence for the whole value it wrote, and the record does
    // not say how wide the object's values are: step by the widest one found.
    let mut at = 0;
    while at < size {
        crate::instrumentation::record_deterministic_work(1);
        let start = object.offset_by_bytes(at);
        let Some(width) = [8, 4, 2, 1].into_iter().find(|width| {
            at + width <= size
                && elements_are_initialized(memory, point, &start, *width, *width, assumptions)
        }) else {
            return false;
        };
        at += width;
    }
    true
}

/// `state` without the drops since `head` that it wrote again. A loop exit that
/// lost nothing for good adds nothing to what the others lost.
pub(in crate::kernel) fn without_drops_written_again(
    head: &ExecutionState,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<ExecutionState> {
    let point = state.memory_point();
    let mut memory = None;
    for (object, dropped) in state.memory().objects_dropped_since(head.memory()) {
        if every_value_is_written(state.memory(), &point, &object, dropped.size, assumptions) {
            let kept = memory.take().unwrap_or_else(|| state.memory().clone());
            memory = Some(kept.without_dropped_object(&object));
        }
    }
    memory.map(|memory| state.clone().with_memory(memory))
}

/// Whether everything dropped between two states was written again by the
/// second. A loop head stands for every pass, so it cannot say what one took.
pub(in crate::kernel) fn dropped_memory_is_written_again(
    head: &ExecutionState,
    end: &ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    let point = end.memory_point();
    end.memory()
        .objects_dropped_since(head.memory())
        .into_iter()
        .all(|(object, dropped)| {
            every_value_is_written(end.memory(), &point, &object, dropped.size, assumptions)
        })
}

/// The same limit for an object whose element width is not known, in bytes.
const DEFINED_EVIDENCE_BYTE_LIMIT: u32 = 4 * DEFINED_EVIDENCE_ELEMENT_LIMIT;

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

/// Whether storage recorded as unwritten may lie under `range`, by its own
/// spelling or by what the facts say about it. A local block is not asked.
fn may_hold_unwritten_storage(
    memory: &SymbolicMemory,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    asked: Asked<'_>,
    assumptions: &PureFactContext,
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
    let recorded = match asked {
        Asked::Returned(resources) => {
            super::unwritten_overlap::returned_range_may_meet_unwritten_object_elsewhere(
                memory,
                resources,
                range,
                assumptions,
            )
        }
        Asked::Lent(_) | Asked::Copied => meets_unwritten(),
    };
    recorded
        || memory.is_uninitialized_heap_address(&start, heap_width, assumptions)
        || super::unwritten_overlap::range_may_meet_unwritten_object(
            memory,
            range,
            returned_by,
            assumptions,
        )
        || super::unwritten_overlap::spellings_on_its_line(&start, assumptions)
            .iter()
            .skip(1)
            .any(|alias| {
                // The question above placed the objects of the range's block.
                memory.written_block_may_be_uninitialized(alias, heap_width)
                    || (alias.base != start.base
                        && memory.written_storage_may_be_uninitialized(alias, heap_width))
            })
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
    let tracked = (start.base.is_local_block() && memory.has_block(&start.base))
        || may_hold_unwritten_storage(memory, range, value_runs, asked, assumptions);
    if !tracked
        || (range.constant_byte_count().is_none()
            && super::unwritten_overlap::is_empty(range, assumptions))
    {
        return true;
    }
    range_is_written(memory, point, range, value_runs, assumptions, asked)
}

/// Whether every byte of the range that holds a value is known to be written.
fn range_is_written(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
    asked: Asked<'_>,
) -> bool {
    let start = range.start_pointer();
    let bytes = range.constant_byte_count();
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
        (None, _) if memory.holds_whole_value(&start) => true,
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
    // Both bounds are whole elements, and evidence is kept per element.
    let width = range.element_width();
    let offset = AddressOffset::add(range.base().offset.clone(), AddressOffset::constant(first));
    let longest = MemoryRange::new_with_element_width(
        range.base().with_offset(offset),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(length / width),
        width,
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
        || super::unwritten_overlap::spellings_on_its_line(start, assumptions)
            .iter()
            .skip(1)
            .any(&written_at)
        // A store through an equal pointer is kept at the storage it reaches.
        || written_at(&assumptions.equality_graph.storage_address(start))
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
        let names = || super::unwritten_overlap::spellings_on_its_line(&element, assumptions);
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
