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
use crate::kernel::api::contract_certification::input_initialization::initialized_segment_range_fact;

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
    caller: &ExecutionState,
    interface: &FunctionContractInterface,
    values: &VerifiedCallArguments,
    borrowed: &[CheckedResourceFact],
    environment: &ExecutionEnvironment,
    assumptions: &PureFactContext,
) -> Result<Option<CallInitialization>, RuntimeError> {
    if let Some(effect) = interface.representation_copy {
        return representation_copy_initialization(
            [state, caller],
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
/// Another source that counts as initialized, or that a clause the `caller`
/// holds claims written, lets an ordinary call transition
/// keep old destination initialization. Otherwise the transition replaces it
/// using the exact copied span. Unknown placement cannot establish that rule.
fn representation_copy_initialization(
    [state, caller]: [&ExecutionState; 2],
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
    let viewed = raw_copy_source(effect, Some(source), inputs);
    let raw_source = RawCopySource {
        // A plain view already has an input initialization obligation.
        raw: effect.source != RepresentationCopySource::Initialized,
        view: viewed.as_deref(),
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
    ) || held_range_is_written(caller, source_view, assumptions)
    {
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

/// The range a copy reads through clauses that let its bytes be unwritten.
fn raw_copy_source<'a>(
    effect: RepresentationCopyEffect,
    source: Option<&Address>,
    inputs: &'a [CheckedResourceFact],
) -> Option<std::borrow::Cow<'a, MemoryRange>> {
    use std::borrow::Cow;
    let input = |index: usize| {
        let input = inputs.get(index)?;
        (input.section_index == Some(index)).then_some(&input.fact)
    };
    match effect.source {
        RepresentationCopySource::Initialized => None,
        RepresentationCopySource::RawView(index) => input(index)
            .filter(|fact| fact.is_view())
            .and_then(ResourceFact::memory_range)
            .map(Cow::Borrowed),
        // The destination's own clause has the source's length.
        RepresentationCopySource::RawInParts => input(effect.destination_input)
            .and_then(ResourceFact::memory_own_range)
            .and_then(|range| Some(Cow::Owned(range.with_base(source?.clone())))),
    }
}

/// The destination of a copy whose `caller` shows every source byte written.
/// The copy's own clause says only `uninitialized(...)`, since it may move
/// unwritten bytes too. A copy loop between plain clauses claims the same.
pub(super) fn copied_range_written(
    caller: &ExecutionState,
    interface: &FunctionContractInterface,
    values: Option<&[ProgramValue]>,
    inputs: &[CheckedResourceFact],
    assumptions: &PureFactContext,
) -> Option<MemoryRange> {
    let effect = interface.representation_copy?;
    let source = values
        .and_then(|values| representation_copy_arguments(values, effect))
        .map(|(_, source, _)| source);
    let source = &*raw_copy_source(effect, source, inputs)?;
    let destination = inputs
        .get(effect.destination_input)
        .filter(|input| input.section_index == Some(effect.destination_input))?
        .fact
        .memory_own_range()?;
    let (memory, point) = (caller.memory(), caller.memory_point());
    let shown = held_range_is_written(caller, source, assumptions)
        || source.constant_byte_count().is_some_and(|bytes| {
            bytes_are_initialized(
                memory,
                &point,
                &source.start_pointer(),
                bytes,
                1,
                assumptions,
            )
        }) && padding_is_initialized(memory, &point, source, None, None, assumptions);
    shown.then(|| destination.clone().claimed_written(true))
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
    // An index in the source, or a number of whole objects only the facts
    // know. The destination must hold the same objects, or be a local, where the rest can be marked.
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
            .map(|padding| {
                let count = bytes
                    .filter(|_| destination.base.is_local_block())
                    .map(|bytes| bytes.div_ceil(padding.stride()));
                CallInitialization::Padding {
                    objects: vec![(destination.clone(), count, padding.clone())],
                    rest: None,
                }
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

/// Check plain memory inputs, deferring symbolic scalar ranges to a checked
/// proof obligation when their initialization records are insufficient.
pub(super) fn call_input_initialization<'a>(
    state: &ExecutionState,
    // The state that still holds what the call lends or gives away.
    holder: &ExecutionState,
    caller: Option<&Lender<'_>>,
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
        if state.memory().has_unwritten_objects()
            && one_clause_claims_written(holder, range, assumptions)
        {
            continue;
        }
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
        if held_range_is_written(holder, range, assumptions) {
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
            && range.constant_byte_count().is_none()
            && let Some(index) = input.section_index
            && let Some(segment) = segment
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

/// Whether the facts state that every element of a range of symbolic length is
/// defined: one exact lookup of the fact a contract's clause publishes.
fn symbolic_range_is_defined(
    state: &ExecutionState,
    names: &ExecutionState,
    segment: &MemorySegment,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    range.constant_byte_count().is_none()
        && initialized_segment_range_fact(state, names, segment, range)
            .is_some_and(|fact| assumptions.settles_exactly(&fact))
}

/// The first memory clause of a resource body that claims initialized bytes
/// the state has not written. Folding such a body would hide them from the
/// checks at calls and returns, which see only the folded resource. `children`
/// pairs each evaluated range with the index of the clause that wrote it, and
/// `names` binds the clauses' variables. A range of symbolic length may be
/// shown written by the fact that every element of it is defined.
pub(in crate::kernel) fn unwritten_body_range<'a>(
    state: &ExecutionState,
    names: &ExecutionState,
    clauses: &[ResourceSpec],
    definitions: &[CompositeResourceDefinition],
    children: impl IntoIterator<Item = (usize, &'a MemoryRange)>,
    assumptions: &PureFactContext,
) -> Option<&'a MemoryRange> {
    let lender = Lender::new(state, definitions);
    children.into_iter().find_map(|(index, range)| {
        let segment = clauses
            .get(index)
            .and_then(|spec| spec.term().memory_segment());
        (!segment.is_some_and(MemorySegment::is_uninitialized)
            && !held_bytes_are_written(
                state,
                &lender,
                range,
                segment.and_then(MemorySegment::value_runs),
                segment.and_then(MemorySegment::padding),
                assumptions,
            )
            && !segment.is_some_and(|segment| {
                symbolic_range_is_defined(state, names, segment, range, assumptions)
            }))
        .then_some(range)
    })
}

/// Whether the holder of `range`, who is to put it in a resource, has written
/// it. A fold takes these bytes from the holder as a call takes its input.
fn held_bytes_are_written(
    state: &ExecutionState,
    lender: &Lender<'_>,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    padding: Option<&ObjectPadding>,
    assumptions: &PureFactContext,
) -> bool {
    let point = state.memory_point();
    let padding_is_written = || {
        padding_is_initialized(
            state.memory(),
            &point,
            range,
            value_runs,
            padding,
            assumptions,
        )
    };
    // The clause that holds them is one lookup, asked before their other names.
    (state.memory().may_hold_unwritten_storage()
        && one_clause_claims_written(state, range, assumptions))
        || (check_range_initialization(
            state.memory(),
            &point,
            range,
            value_runs,
            assumptions,
            Asked::Lent(Some(lender)),
        ) && padding_is_written())
        || held_range_is_written(state, range, assumptions)
        || range_is_stated_defined(state, range, assumptions)
        || (range_is_written_as_owned(state, range, value_runs, assumptions)
            && padding_is_written())
}

/// Whether a plain clause of a resource body could take `range` from the state
/// as it is, by [`held_bytes_are_written`]. Covers what a fact states defined.
pub(in crate::kernel) fn clause_can_be_folded_as_written(
    state: &ExecutionState,
    range: &MemoryRange,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> bool {
    let lender = Lender::new(state, definitions);
    held_bytes_are_written(state, &lender, range, None, None, assumptions)
}

/// [`clause_can_be_folded_as_written`] for a range the loop `head` holds,
/// asked of its fields alone where the head does not know its padding written:
/// a pass that leaves that padding unwritten takes nothing the head has.
pub(in crate::kernel) fn clause_can_be_folded_as_at_head(
    head: &ExecutionState,
    end: &ExecutionState,
    range: &MemoryRange,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> bool {
    let padding = (!padding_under_clause_is_written(head, range, assumptions))
        .then(|| head.memory().padding_at(&range.start_pointer()))
        .flatten();
    if padding.is_none() {
        return clause_can_be_folded_as_written(end, range, definitions, assumptions);
    }
    let lender = Lender::new(end, definitions);
    held_bytes_are_written(end, &lender, range, None, padding, assumptions)
}

/// Whether the elements in `range`, which the state holds by a clause of its
/// own and an iterated clause is to take, are written.
pub(in crate::kernel) fn iterated_elements_are_written(
    state: &ExecutionState,
    range: &MemoryRange,
    padding: Option<&ObjectPadding>,
    assumptions: &PureFactContext,
) -> bool {
    // No body is opened for them, so no definition is needed.
    let lender = Lender::new(state, &[]);
    held_bytes_are_written(state, &lender, range, None, padding, assumptions)
}

/// Whether the bytes of `range` are written under the name their one owner
/// gives them, with each bound at the constant the facts state for it. A
/// clause may name a local's storage by a function of a parameter, and its
/// length by another. Only written bytes count here: a name memory does not
/// track answers no.
fn range_is_written_as_owned(
    state: &ExecutionState,
    range: &MemoryRange,
    value_runs: Option<&[(u32, u32)]>,
    assumptions: &PureFactContext,
) -> bool {
    let Some((start, bytes)) = range.known_constant_span(assumptions) else {
        return false;
    };
    let named = state.resources().memory_fact_as_owned(
        &ResourceFact::own(Resource::Memory(range.clone())),
        assumptions,
    );
    let Some(named) = named.memory_range() else {
        return false;
    };
    let first = named.base().offset_by_bytes(start);
    let whole = [(0, bytes)];
    value_runs
        .unwrap_or(&whole)
        .iter()
        .all(|&(offset, length)| {
            let width = if value_runs.is_some() {
                length
            } else {
                range.element_width()
            };
            offset.checked_add(length).is_some_and(|end| end <= bytes)
                && bytes_are_initialized(
                    state.memory(),
                    &state.memory_point(),
                    &first.offset_by_bytes(offset),
                    length,
                    width,
                    assumptions,
                )
        })
}

/// The initialization a held body carries, set in `state` when it is opened.
/// Every fold checked the plain clauses, so their bytes are written: a range
/// of known size is recorded so, and the clause of a symbolic one claims it.
/// An `uninitialized(...)` clause marks its bytes unwritten.
///
/// A plain clause of bytes no mark can meet needs no record, except where
/// `marks_may_follow`: a body opened later may mark bytes under a pointer not
/// known to differ, and then nothing would say that these are written. A local
/// the clause names, by its address or a pointer equal to it, does need one: a
/// call that took the local left it with no value, and here it gets one back.
pub(in crate::kernel) fn open_body_initialization<'a>(
    mut state: ExecutionState,
    segments: impl Iterator<Item = (&'a MemorySegment, &'a MemoryRange)>,
    marks_may_follow: bool,
    assumptions: &PureFactContext,
) -> ExecutionState {
    let (unwritten, written): (Vec<_>, Vec<_>) =
        segments.partition(|(segment, _)| segment.is_uninitialized());
    // Marked first: the marks decide which plain clauses need the record.
    state = state.with_initialization_view(unwritten.into_iter().map(|(_, range)| range), []);
    let mut recorded = Vec::new();
    let mut returned_locals = Vec::new();
    for (segment, range) in written {
        let (start, bytes) = match range.constant_byte_count() {
            Some(bytes) => (range.start_pointer(), bytes),
            // Fields the facts know, as in `d[lo..hi]`, may bound the clause.
            None => match range.known_constant_span(assumptions) {
                Some((first, bytes)) if segment.value_runs().is_none() => {
                    (range.base().offset_by_bytes(first), bytes)
                }
                _ => continue,
            },
        };
        let valueless = locals_without_value(&state, &start, assumptions);
        // Bytes with no unwritten record under this address need none that
        // says they are written.
        let memory = state.memory();
        if !marks_may_follow
            && valueless.is_empty()
            && memory
                .unwritten_objects_in_block(&start.base)
                .next()
                .is_none()
            && !own_storage_is_tracked(memory, &start, 1, widest_span(range), assumptions)
        {
            continue;
        }
        returned_locals.extend(valueless);
        recorded.extend(
            segment
                .value_runs()
                .unwrap_or(&[(0, bytes)])
                .iter()
                .filter(|(offset, length)| {
                    offset.checked_add(*length).is_some_and(|end| end <= bytes)
                })
                .map(|&(offset, length)| (start.offset_by_bytes(offset), length)),
        );
    }
    state = state.with_initialization_view([], recorded);
    for slot in &returned_locals {
        crate::kernel::eval::refresh_scalar_local_from_memory(&mut state, slot, assumptions);
    }
    state
}

/// The scalar locals at `start`, or at an address the facts state equal to it,
/// that hold no value. One index lookup.
fn locals_without_value(
    state: &ExecutionState,
    start: &Address,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let blocks = if start.base.is_local_block() {
        vec![start.base.clone()]
    } else {
        assumptions.equality_graph.local_slot_alias_blocks(start)
    };
    blocks
        .into_iter()
        .map(|block| Address::new(block, AddressOffset::constant(0)))
        .filter(|slot| {
            let name = state.locals.name_for_slot(slot);
            name.is_some_and(|name| state.locals.is_uninitialized_object(name.clone()))
        })
        .collect()
}

/// `state`, a scratch frame that evaluates one body's clauses in order, once
/// `clause` gave `child`. A later clause may read its base through this one,
/// whose bytes are written unless it says otherwise.
pub(in crate::kernel) fn with_evaluated_body_clause(
    state: ExecutionState,
    clause: &ResourceSpec,
    child: &ResourceFact,
    assumptions: &PureFactContext,
) -> ExecutionState {
    // A body opened from its arguments alone stands at no memory to mark.
    if state.at.is_none() {
        return state;
    }
    let segment = clause.term().memory_segment().zip(child.memory_range());
    // The first unwritten clause of a body marks memory that held no mark.
    if !state.holds_unwritten_objects()
        && !segment.is_some_and(|(segment, _)| segment.is_uninitialized())
    {
        return state;
    }
    open_body_initialization(state, segment.into_iter(), false, assumptions)
}

/// `state` with the bytes its folded `owners` hold as `uninitialized(...)`
/// recorded as unwritten, and those of their plain clauses as written. A call,
/// a loop head and an unfold give out resources whose bodies this function
/// never opened, and every read through a folded resource asks the memory. One
/// level: what a nested resource holds is recorded when its owner is opened.
/// Cost is the clauses of the owners, and none where no definition has an
/// `uninitialized(...)` clause or a struct with padding.
pub(in crate::kernel) fn with_folded_body_initialization<'a>(
    state: ExecutionState,
    owners: impl Iterator<Item = &'a ResourceFact> + Clone,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> ExecutionState {
    let state = with_folded_padding_unwritten(state, owners.clone(), definitions, assumptions);
    with_folded_body_records(state, owners, definitions, assumptions)
}

/// `state` with the padding of the structs its folded `owners` hold recorded
/// as unwritten, at each level a folded resource can be read through: the fold
/// that made each promised the fields and nothing about the padding.
pub(in crate::kernel) fn with_folded_padding_unwritten<'a>(
    state: ExecutionState,
    owners: impl Iterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> ExecutionState {
    // The fold that made each owner checked its clauses.
    let established = super::reading_returned_clauses(assumptions).assume_entry_clause_spans();
    let mut padding = Vec::new();
    for owner in owners.filter(|fact| fact.is_own()) {
        super::composite_expansion::folded_body_padding(
            owner.resource(),
            definitions,
            &state,
            &established,
            &mut Vec::new(),
            &mut padding,
        );
    }
    state.opening_object_padding(padding)
}

/// [`with_folded_body_initialization`] without the padding.
pub(in crate::kernel) fn with_folded_body_records<'a>(
    mut state: ExecutionState,
    owners: impl Iterator<Item = &'a ResourceFact> + Clone,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> ExecutionState {
    let unwritten = folded_unwritten_ranges(&state, owners.clone(), definitions, assumptions);
    state = state.with_initialization_view(unwritten.iter(), []);
    if !state.holds_unwritten_objects() {
        return state;
    }
    // The fold that made each owner checked its clauses.
    let established = super::reading_returned_clauses(assumptions).assume_entry_clause_spans();
    // A resource held no times has no bytes.
    for owner in owners.filter(|fact| fact.has_proven_positive_quantity(assumptions)) {
        state = match owner.resource() {
            Resource::Instance(instance) => {
                let children = super::composite_expansion::instance_body_memory_children(
                    instance,
                    definitions,
                    &state,
                    assumptions,
                );
                super::composite_expansion::open_instance_body_initialization(
                    instance,
                    definitions,
                    &children,
                    state,
                    assumptions,
                )
            }
            // A guarded body claims nothing until its guard is known.
            composite @ Resource::Composite { name, .. }
                if definitions
                    .binary_search_by(|definition| definition.name().cmp(name))
                    .is_ok_and(|index| definitions[index].condition.is_none()) =>
            {
                let Ok(children) = super::composite_expansion::lower_composite_resource_contained(
                    composite,
                    definitions,
                    &state,
                    &established,
                ) else {
                    continue;
                };
                super::composite_expansion::open_composite_memory_initialization(
                    composite,
                    definitions,
                    &children,
                    state.clone(),
                    assumptions,
                )
                .unwrap_or(state)
            }
            _ => state,
        };
    }
    state
}

/// What a call that takes `effects` makes the caller forget about which bytes
/// are written, where a folded resource goes or comes back: what it wrote
/// itself outside the memory clauses `lent`, and the objects it held unwritten
/// wholly inside the folded `owners`. The returned clauses say again what they
/// establish. A mark that stayed would be compared with every later read.
pub(in crate::kernel) fn handed_over_bytes<'a>(
    caller: &ExecutionState,
    owners: impl Iterator<Item = &'a ResourceFact>,
    effects: &[MemoryRange],
    lent: &[CheckedResourceFact],
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> HandedOverBytes {
    // Memory a clause of its own lends stays apart from every folded body, so
    // what the caller wrote there is still written.
    let lent_clauses = lent
        .iter()
        .filter(|input| input.fact.memory_range().is_some())
        .map(|input| input.fact.clone());
    let lent_beside_unnamed = if effects.iter().any(MemoryRange::is_unnamed_footprint) {
        ResourceContext::new_with_equalities(assumptions).unchecked_with_facts(lent_clauses)
    } else {
        ResourceContext::new()
    };
    let lent = lent
        .iter()
        .filter_map(|input| input.fact.memory_range())
        .collect::<BTreeSet<_>>();
    HandedOverBytes {
        lent: lent_beside_unnamed,
        written: effects
            .iter()
            .filter(|range| !lent.contains(range))
            .cloned()
            .collect(),
        unwritten: if caller.holds_unwritten_objects() {
            // A mark may stand for more bytes than the folded resource took of
            // them. It goes only where the resource has them all, and the call
            // took one.
            let taken = owners.filter(|fact| fact.has_proven_positive_quantity(assumptions));
            folded_unwritten_ranges(caller, taken, definitions, assumptions)
                .iter()
                .map(|range| (range.start_pointer(), range))
                .filter_map(|(object, range)| match range.constant_byte_count() {
                    Some(bytes) => caller.memory().unwritten_object_within(object, bytes),
                    None => caller.resources().whole_unwritten_clause(&object, range),
                })
                .collect()
        } else {
            Vec::new()
        },
    }
}

/// Whether `fact` owns a folded resource that may hold unwritten bytes, at
/// any depth. Whoever it is handed to may leave them unwritten, so what this
/// function wrote there before is no evidence after.
pub(in crate::kernel) fn owns_hidden_unwritten_bytes(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    fact.is_own() && resource_hides_unwritten_bytes(fact.resource(), definitions)
}

fn resource_hides_unwritten_bytes(
    resource: &Resource,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    match resource {
        Resource::Composite { name, .. } | Resource::Token { name, .. } => {
            family_hides_unwritten_bytes(name, definitions)
        }
        Resource::Instance(instance) => family_hides_unwritten_bytes(instance.name(), definitions),
        Resource::Parameter(_) => true,
        Resource::Star(pair) => {
            resource_hides_unwritten_bytes(&pair.0, definitions)
                || resource_hides_unwritten_bytes(&pair.1, definitions)
        }
        _ => false,
    }
}

/// Whether an owner of family `name` may hold bytes left unwritten: its body
/// says so at some depth, or it is or owns an abstract resource, which holds
/// whatever was moved into it.
pub(in crate::kernel) fn family_hides_unwritten_bytes(
    name: &str,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    match definitions.binary_search_by(|definition| definition.name().cmp(name)) {
        Ok(index) => {
            definitions[index].may_hold_unwritten()
                || definitions[index].owns_an_abstract_resource()
        }
        Err(_) => crate::kernel::primitives::token_may_hold_memory(name),
    }
}

/// Whether a resource of family `name` may hold unwritten bytes at any depth.
/// A family without a definition here counts.
fn family_may_hold_unwritten(name: &str, definitions: &[CompositeResourceDefinition]) -> bool {
    definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .map_or(true, |index| definitions[index].may_hold_unwritten())
}

/// `memory` after `given`, whose footprint is `ranges`, went to another
/// thread: a mutex or a publication hands it back as its body describes it.
/// `kept` is what this thread still holds, where a range has no name.
pub(in crate::kernel) fn without_given_written_records(
    mut memory: SymbolicMemory,
    given: &ResourceFact,
    ranges: &[MemoryRange],
    kept: Option<&CallKeptOwnership>,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> SymbolicMemory {
    if owns_hidden_unwritten_bytes(given, definitions) {
        memory.forget_written_ranges(ranges.iter(), kept, assumptions);
    }
    memory
}

/// `state`, a loop head, without the evidence of what the function wrote
/// inside the folded resources it holds: an earlier pass had them. Memory it
/// owns by a clause of its own is apart from every folded resource; a view may
/// be the reading a folded resource lends, so it keeps nothing.
pub(in crate::kernel) fn without_hidden_written_records(
    state: ExecutionState,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> ExecutionState {
    let mut ranges = Vec::new();
    for fact in state.resources().facts() {
        if owns_hidden_unwritten_bytes(fact, definitions) {
            ranges.extend(
                checked_owned_memory_ranges(fact, definitions, &state, assumptions)
                    .unwrap_or_else(|| vec![MemoryRange::unnamed_footprint()]),
            );
        }
    }
    let owned = if ranges.iter().any(MemoryRange::is_unnamed_footprint) {
        let owned = state
            .resources()
            .flat_owned_memory_ranges()
            .keys()
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .cloned()
            .map(ResourceFact::own_memory)
            .collect::<Vec<_>>();
        ResourceContext::new_with_equalities(assumptions).unchecked_with_facts(owned)
    } else {
        ResourceContext::new()
    };
    let kept = CallKeptOwnership::new(
        owned.clone(),
        CallKeptRanges::new(ResourceContext::new(), vec![], None),
        assumptions,
    );
    // The object of a scalar local, which its cached value is evidence for.
    let scalar_at = |slot: &Address| {
        crate::instrumentation::record_deterministic_work(1);
        state
            .locals
            .name_for_slot(slot)
            .and_then(|name| state.locals.scalar_object_type(name))
            .map(crate::kernel::AccessExtent::of_type)
    };
    let mut slots = Vec::new();
    for range in &ranges {
        if range.is_unnamed_footprint() {
            let reachable = state.locals.pointer_reachable_slots();
            let left = reachable.filter(|slot| {
                scalar_at(slot).is_some_and(|extent| {
                    owned
                        .owned_memory_member_covering_extent(slot, extent, assumptions)
                        .is_none()
                })
            });
            slots.extend(left.cloned());
        } else if range.base().base.is_local_block() {
            let slot = range.base().with_offset(AddressOffset::constant(0));
            slots.extend(scalar_at(&slot).map(|_| slot));
        }
    }
    let (mut state, forgot) =
        state.without_written_records(ranges.iter(), &slots, Some(&kept), assumptions);
    // A local's binding says again whether its bytes are written.
    if forgot {
        refresh_locals_after_forgetting(&mut state, &ranges, &owned, assumptions);
    }
    state
}

/// The ranges the bodies of the folded `owners` hold as `uninitialized(...)`,
/// one level deep, where the facts decide those bodies. An answer without a
/// range does not say its bytes are written: an undecided body gives none, and
/// a read or a lend of what it holds asks the clause that supplies it
/// ([`ReadAuthority::promises_no_value`], [`Lender`]).
fn folded_unwritten_ranges<'a>(
    state: &ExecutionState,
    owners: impl Iterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Vec<MemoryRange> {
    let mut unwritten = Vec::new();
    for owner in owners.filter(|fact| fact.is_own()) {
        let name = match owner.resource() {
            Resource::Composite { name, .. } => name.as_str(),
            Resource::Instance(instance) => instance.name(),
            _ => continue,
        };
        let Ok(index) = definitions.binary_search_by(|definition| definition.name().cmp(name))
        else {
            continue;
        };
        crate::instrumentation::record_deterministic_work(1);
        if !holds_unwritten_clause(&definitions[index]) {
            continue;
        }
        let pieces = match owner.resource() {
            Resource::Instance(instance) => {
                let mut views =
                    instance_arm_read_authority(instance, definitions, state, assumptions);
                views.extend(unmatched_instance_body_views(
                    owner,
                    definitions,
                    state,
                    assumptions,
                ));
                views
            }
            _ => checked_one_level_frontier(owner, definitions, state, assumptions)
                .map(|(_, written)| written)
                .unwrap_or_default(),
        };
        unwritten.extend(
            pieces
                .iter()
                .filter_map(ResourceFact::memory_range)
                .filter(|range| range.promises_no_value)
                .cloned(),
        );
    }
    unwritten
}

/// Whether a clause of `definition`'s own body, in any arm, is
/// `uninitialized(...)`.
pub(in crate::kernel) fn holds_unwritten_clause(definition: &CompositeResourceDefinition) -> bool {
    memory_clauses_in_any_arm(definition).any(MemorySegment::is_uninitialized)
}

/// Whether a clause of `definition`'s own body, in any arm, names structs with
/// padding.
pub(in crate::kernel) fn has_padded_clause(definition: &CompositeResourceDefinition) -> bool {
    memory_clauses_in_any_arm(definition).any(|segment| segment.padding().is_some())
}

fn memory_clauses_in_any_arm(
    definition: &CompositeResourceDefinition,
) -> impl Iterator<Item = &MemorySegment> {
    let arms = definition.matched.iter().flat_map(|body| &body.arms);
    definition
        .contains()
        .iter()
        .chain(arms.flat_map(|arm| &arm.contains))
        .filter_map(|clause| clause.term().memory_segment())
}

/// Whether the unwritten marks a loop body added concern only memory it folded
/// away again, or bytes the head already takes as unwritten. A folded resource
/// gives no authority to read such bytes, and unfolding it marks them again, so
/// a head without the marks admits nothing the back edge refuses. Memory the
/// back edge holds directly is apart from what it holds folded, so only a range
/// named from a marked object's own pointer can meet a mark; it must count as
/// written wherever it does. Each mark is judged for itself: that the head
/// holds some other byte of the range as unwritten excuses nothing. The marks
/// are compared first, so a pass that adds none costs one identity check.
pub(in crate::kernel) fn new_marks_touch_only_folded_memory(
    head: &ExecutionState,
    back_edge: &ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    let (before, after) = (head.memory(), back_edge.memory());
    if before.has_same_unwritten_marks(after) {
        return true;
    }
    let Some(added) = after.with_only_unwritten_objects_new_since(before) else {
        return true;
    };
    back_edge
        .resources()
        .facts()
        .iter()
        .filter_map(ResourceFact::memory_range)
        .all(|range| {
            crate::instrumentation::record_deterministic_work(1);
            !super::unwritten_overlap::range_may_meet_unwritten_object(
                &added,
                range,
                None,
                assumptions,
            ) || memory_range_is_initialized(
                &added,
                &back_edge.memory_point(),
                range,
                None,
                None,
                assumptions,
            )
        })
}

/// The bytes of `range` are held with no claim that they are written.
pub fn with_unwritten_range(memory: SymbolicMemory, range: &MemoryRange) -> SymbolicMemory {
    match range.constant_byte_count() {
        Some(0) => memory,
        bytes => memory.with_uninitialized_object(
            range.start_pointer(),
            bytes.unwrap_or(SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN),
        ),
    }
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

/// Whether a plain clause over `range` claims every byte of it: a struct's
/// padding holds no value, so a clause over structs claims less.
pub(in crate::kernel) fn segment_claims_whole_cells(
    names: &ExecutionState,
    segment: &MemorySegment,
    range: &MemoryRange,
) -> bool {
    if segment.is_uninitialized() {
        return false;
    }
    // One value of an abstract type, whose size only `sizeof` names. A generic
    // struct is such a type too, but its fields are written one by one.
    if range.symbolic_object().is_none()
        && range.parameter_object().is_some()
        && segment.value_runs().is_none()
    {
        return true;
    }
    let width = range.element_width();
    let is_whole = |runs: &[(u32, u32)]| runs == [(0, width)];
    // One object whose every byte holds a value, as a scalar field does under
    // the name of its struct.
    if range.constant_byte_count() == Some(width) && segment.value_runs().is_some_and(is_whole) {
        return true;
    }
    crate::kernel::eval::program_expression_pointee_type(names, &segment.base).is_some_and(|cell| {
        (cell.is_thin_pointer() || cell.is_bool_or_numeric())
            && cell.byte_width() == width
            && segment.value_runs().is_none_or(is_whole)
    })
}

/// The case of [`held_range_is_written`] that one held clause settles by one
/// indexed lookup. Asked before the record of unwritten objects, which has to
/// find the owner of each object that may lie under the range.
fn one_clause_claims_written(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    !state.memory().holds_copied_unwritten()
        && supplier_claims_written(state, range, assumptions)
        && padding_under_clause_is_written(state, range, assumptions)
}

fn supplier_claims_written(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    let asked = ResourceFact::view_memory(range.clone());
    state
        .resources()
        .supplier_and_claim(&asked, assumptions)
        .is_some_and(|(_, claims)| claims)
}

/// A callee that took the bytes as a struct may have left its padding
/// unwritten. The clause they rejoined does not say so; memory does.
fn padding_under_clause_is_written(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    padding_is_initialized(
        state.memory(),
        &state.memory_point(),
        range,
        None,
        None,
        assumptions,
    )
}

/// `resources` without the claims that the bytes a call left unwritten in a
/// local or heap block are written, and whether no clause can still make one.
/// A claim lasts while its clause holds the bytes, so a copy of unwritten ones
/// has to end it.
pub(super) fn without_claims_a_call_ended(
    mut resources: ResourceContext,
    initialization: Option<&CallInitialization>,
    assumptions: &PureFactContext,
) -> (ResourceContext, bool) {
    let mut ended = true;
    let mut end = |start: &Address, gaps: &dyn Fn(i64) -> Vec<(i64, i64)>| {
        ended &= end_claims_over(&mut resources, start, gaps, assumptions);
    };
    let mut change = initialization;
    while let Some(initialization) = change.take() {
        match initialization {
            CallInitialization::Forget(spans) => {
                for (start, bytes) in spans {
                    end(start, &|at| vec![(at, at + i64::from(*bytes))]);
                }
            }
            CallInitialization::WrittenBut {
                destination,
                unwritten,
                ..
            } if !unwritten.is_empty() => end(destination, &|at| {
                let spans = unwritten.iter().map(|&(offset, length)| {
                    let gap = at + i64::from(offset);
                    (gap, gap + i64::from(length))
                });
                spans.collect()
            }),
            CallInitialization::Padding { objects, rest } => {
                for (start, count, padding) in objects {
                    end(start, &|at| padding.gaps_from(at, *count));
                }
                change = rest.as_deref();
            }
            _ => {}
        }
    }
    (resources, ended)
}

/// Ends the claims that the bytes in `gaps`, asked at the offset of `start`,
/// are written, where `start` is in a local or heap block. False where a clause
/// may still claim one.
fn end_claims_over(
    resources: &mut ResourceContext,
    start: &Address,
    gaps: impl Fn(i64) -> Vec<(i64, i64)>,
    assumptions: &PureFactContext,
) -> bool {
    if !start.base.is_local_block() && !matches!(start.base, AddressBase::Heap(_)) {
        return true;
    }
    // An index may put them anywhere in the block.
    let gaps = start
        .offset
        .as_const()
        .map_or_else(|| vec![(i64::MIN, i64::MAX)], gaps);
    resources.end_claims_in_block(start, &gaps, assumptions)
}

/// `state`, a loop head, with the padding of `objects` unwritten and no clause
/// claiming it written.
pub(in crate::kernel) fn with_padding_unwritten(
    state: ExecutionState,
    objects: &[(Address, Option<u32>, ObjectPadding)],
    assumptions: &PureFactContext,
) -> ExecutionState {
    if objects.is_empty() {
        return state;
    }
    let mut resources = state.resources().clone();
    let mut ended = true;
    for (start, count, padding) in objects {
        let gaps = |at| padding.gaps_from(at, *count);
        ended &= end_claims_over(&mut resources, start, gaps, assumptions);
    }
    let state = state.with_resource_context(resources);
    let state = match ended {
        true => state,
        false => state.with_same_bytes(SymbolicMemory::distrusting_written_claims),
    };
    state.opening_object_padding(objects.iter().cloned())
}

/// `state`, where a struct assignment left the padding of the object at
/// `start` unwritten, with no clause claiming it written.
pub(in crate::kernel) fn without_claims_an_assignment_ended(
    state: ExecutionState,
    start: &Address,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> ExecutionState {
    let gaps = super::padding_gaps(layout);
    if gaps.is_empty() {
        return state;
    }
    let mut resources = state.resources().clone();
    let gaps_from = |at| {
        let spans = gaps.iter().map(|&(gap, length)| {
            let gap = at + i64::from(gap);
            (gap, gap + i64::from(length))
        });
        spans.collect()
    };
    let ended = end_claims_over(&mut resources, start, gaps_from, assumptions);
    let state = state.with_resource_context(resources);
    match ended {
        true => state,
        false => state.with_same_bytes(SymbolicMemory::distrusting_written_claims),
    }
}

/// Whether what the state holds shows every byte of `range` written: the
/// written part of the clause named from the same base covers it, up to one
/// more element at its end that this function wrote itself, as a push does. A
/// call that took a piece leaves several clauses side by side, which are
/// followed from the start of `range`: at most [`WRITTEN_PIECE_LIMIT`] indexed
/// lookups. Between and after them, a piece of constant length may be this
/// function's own stores.
pub fn held_range_is_written(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    if state.memory().holds_copied_unwritten() {
        return false;
    }
    if range.is_empty_under(assumptions) {
        return true;
    }
    if !padding_under_clause_is_written(state, range, assumptions) {
        return false;
    }
    let is_stored = |piece: &MemoryRange| {
        longest_constant_range(piece, assumptions).is_some_and(|longest| {
            longest.constant_byte_count().is_some_and(|bytes| {
                bytes != 0
                    && bytes_are_initialized(
                        state.memory(),
                        &state.memory_point(),
                        &longest.start_pointer(),
                        bytes,
                        longest.element_width(),
                        assumptions,
                    )
            })
        })
    };
    // The clause that holds the bytes claims them, or this function wrote all
    // of it under the name it has there.
    let is_supplied_written = |range: &MemoryRange| {
        let asked = ResourceFact::view_memory(range.clone());
        let supplier = state.resources().supplier_and_claim(&asked, assumptions);
        supplier.is_some_and(|(supplier, claims)| {
            claims
                || supplier.memory_range().is_some_and(|held| {
                    held.base() != range.base()
                        && held.constant_byte_count().is_some()
                        && is_stored(held)
                })
        })
    };
    // One element by its own address alone, whatever else equals it.
    let is_stored_as_named = |element: &MemoryRange| {
        element.constant_byte_count().is_some_and(|bytes| {
            let start = element.start_pointer();
            let cell = state.memory().known_value(&start);
            bytes != 0
                && (cell.is_some_and(|value| value.byte_width() >= bytes)
                    || state.memory().has_initialized_bytes_at_spelling_under(
                        &start,
                        bytes,
                        assumptions,
                    ))
        })
    };
    let reached_from = |range: &MemoryRange| {
        let mut rest = range.clone();
        for _ in 0..WRITTEN_PIECE_LIMIT {
            let parts: Vec<_> = state
                .resources()
                .memory_ranges_beside(&rest)
                .flat_map(|held| held.written_parts(assumptions))
                .collect();
            if parts
                .iter()
                .any(|part| written_part_reaches(state, part, &rest, assumptions))
                || is_supplied_written(&rest)
            {
                return true;
            }
            let after_part = parts
                .iter()
                .find_map(|part| rest_after_written_part(part, &rest, assumptions))
                // Before a clause, elements this function wrote itself.
                .or_else(|| {
                    let [start, end] = rest.stored_bounds();
                    let between = |start: &StoredMachineTerm, end: &StoredMachineTerm| {
                        rest.with_stored_bounds(rest.base().clone(), start.clone(), end.clone())
                    };
                    parts.iter().find_map(|part| {
                        let [from, _] = part.stored_bounds();
                        (part.kind() == rest.kind()
                            && part.element_width() == rest.element_width()
                            && is_stored(&between(start, from)))
                        .then(|| between(from, end))
                    })
                });
            // A piece taken as `p + i` is held under that name.
            let after = after_part.or_else(|| {
                let (first, after) = split_first_element(&rest, assumptions)?;
                state
                    .resources()
                    .memory_ranges_beside(&first)
                    .flat_map(|held| held.written_parts(assumptions))
                    .find_map(|piece| rest_after_piece(&piece, &first, &rest, assumptions))
                    .or_else(|| {
                        (is_supplied_written(&first) || is_stored_as_named(&first)).then_some(after)
                    })
            });
            let Some(after) = after else {
                return false;
            };
            // Behind it, too.
            if after.is_empty_under(assumptions) || is_stored(&after) {
                return true;
            }
            rest = after;
        }
        false
    };
    // The clause may name the bytes through a cell holding their base. Only
    // the one address the facts equate with it is tried.
    reached_from(range)
        || assumptions
            .unique_exact_pointer_alias(range.base())
            .is_some_and(|base| {
                let [start, end] = range.stored_bounds();
                reached_from(&range.with_stored_bounds(base.clone(), start.clone(), end.clone()))
            })
}

/// Whether a fact states every element of `range` defined at this state: one
/// exact lookup for each scalar type the elements may have. A range of known
/// size may be stated byte by byte instead, at the `uint64` index a proof
/// writes after `memset`: one more lookup.
pub fn range_is_stated_defined(
    state: &ExecutionState,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::api::contract_certification::input_initialization::initialized_scalar_range_fact;
    element_types_of_width(range.element_width())
        .iter()
        .any(|cell| {
            assumptions.settles_exactly(&initialized_scalar_range_fact(state, range, *cell))
        })
        || range.constant_byte_count().is_some_and(|bytes| {
            let literal = |value: u32| {
                KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(value))
            };
            let bytes =
                MemoryRange::new_wide(range.start_pointer(), &literal(0), &literal(bytes), 1);
            assumptions.settles_exactly(&initialized_scalar_range_fact(
                state,
                &bytes,
                ProgramType::UInt8,
            ))
        })
}

/// The most adjacent clauses followed to show one range written.
const WRITTEN_PIECE_LIMIT: usize = 8;

/// Whether the facts order two bounds of `range`'s index type as stated.
fn bounds_compare(
    range: &MemoryRange,
    relation: CompareRelation,
    left: &StoredMachineTerm,
    right: &StoredMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::assumptions::{index_comparison, wide_index_comparison};
    let (left, right) = (left.operand_view(), right.operand_view());
    let order = if range.has_wide_bounds() {
        wide_index_comparison(relation, left, right)
    } else {
        index_comparison(relation, left, right)
    };
    assumptions.decide_boolean_operand(order.producer_view()) == Some(true)
}

/// The index after `bound` in `range`'s index type.
fn bound_after(range: &MemoryRange, bound: &StoredMachineTerm) -> Option<StoredMachineTerm> {
    let index_type = if range.has_wide_bounds() {
        MachineIntegerType::UInt64
    } else {
        MachineIntegerType::Int32
    };
    let one = SharedMachineIntegerTerm::literal(index_type, 1);
    bound_plus(range, bound, one.operand_view())
}

/// The index `count` after `bound` in `range`'s index type, which `count` has.
fn bound_plus(
    range: &MemoryRange,
    bound: &StoredMachineTerm,
    count: MachineOperandView<'_>,
) -> Option<StoredMachineTerm> {
    use crate::kernel::assumptions::{index_binary, wide_index_binary};
    let add = if range.has_wide_bounds() {
        wide_index_binary
    } else {
        index_binary
    };
    let sum = add(MachineBinaryOp::Add, bound.operand_view(), count);
    StoredMachineTerm::from_operand(sum.operand_view())
}

/// What is left of `range` behind `piece`, the first elements of it held as
/// `p + i`, which `first` names. A piece past the end leaves nothing. Of a
/// length not below zero, a sum that wraps ends before the start and leaves
/// more to show, not less.
fn rest_after_piece(
    piece: &MemoryRange,
    first: &MemoryRange,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<MemoryRange> {
    let [from, count] = piece.stored_bounds();
    if piece.base() != first.base()
        || piece.kind() != range.kind()
        || piece.element_width() != range.element_width()
        || piece.has_wide_bounds() != range.has_wide_bounds()
        || from != first.stored_bounds()[0]
        || !bounds_compare(range, CompareRelation::LessEqual, from, count, assumptions)
    {
        return None;
    }
    let [start, end] = range.stored_bounds();
    let after = bound_plus(range, start, count.operand_view())?;
    (after != *start).then(|| range.with_stored_bounds(range.base().clone(), after, end.clone()))
}

/// The first element of a range the facts show nonempty, and the rest.
fn split_first_element(
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<(MemoryRange, MemoryRange)> {
    let [start, end] = range.stored_bounds();
    if !bounds_compare(range, CompareRelation::LessThan, start, end, assumptions) {
        return None;
    }
    let second = bound_after(range, start)?;
    let part = |start: &StoredMachineTerm, end: &StoredMachineTerm| {
        range.with_stored_bounds(range.base().clone(), start.clone(), end.clone())
    };
    // Named as a call taking one element at `p + i` names it.
    let width = range.element_width();
    let first = crate::kernel::range_element_address(
        range.base(),
        start.operand_view(),
        width,
        range.kind(),
    );
    let literal = |value| KernelTerm::machine_word(MachineIntegerType::Int32, value);
    let first = MemoryRange::new_with_element_width(first, &literal(0), &literal(1), width);
    Some((first, part(&second, end)))
}

/// What is left of `range` behind `part`, which holds its first element.
fn rest_after_written_part(
    part: &MemoryRange,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<MemoryRange> {
    if part.kind() != range.kind() || part.element_width() != range.element_width() {
        return None;
    }
    let ([part_start, part_end], [start, end]) = (part.stored_bounds(), range.stored_bounds());
    let holds = |relation, left: &StoredMachineTerm, right: &StoredMachineTerm| {
        bounds_compare(part, relation, left, right, assumptions)
    };
    // From an equal start nothing is skipped even where `part` may be empty.
    let begins_it = part_end != start
        && (part_start == start
            || holds(CompareRelation::Equal, part_start, start)
            || (holds(CompareRelation::LessEqual, part_start, start)
                && holds(CompareRelation::LessThan, start, part_end)));
    begins_it.then(|| range.with_stored_bounds(range.base().clone(), part_end.clone(), end.clone()))
}

/// Whether `part`, which is written, covers `range` up to one more element at
/// its end or its start that this function wrote itself.
fn written_part_reaches(
    state: &ExecutionState,
    part: &MemoryRange,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::primitives::memory_range_covers;
    if memory_range_covers(part, range, assumptions) {
        return true;
    }
    if part.kind() != range.kind() {
        return false;
    }
    let wide = part.has_wide_bounds();
    let width = range.element_width();
    let ([part_start, part_end], [start, end]) = (part.stored_bounds(), range.stored_bounds());
    let compare = |relation, left: &StoredMachineTerm, right: &StoredMachineTerm| {
        bounds_compare(part, relation, left, right, assumptions)
    };
    let after = |bound: &StoredMachineTerm| bound_after(part, bound);
    let element_at = |bound: &StoredMachineTerm| {
        crate::kernel::range_element_address(part.base(), bound.operand_view(), width, part.kind())
    };
    let is_written = |element: &Address| written(state.memory(), element, width, assumptions);
    // A signed 64-bit length is converted for the bound, but the program
    // indexes with it as it is: the same element where it is not negative.
    let signed_end = || {
        let (_, index_type, _, index) = part_end.operand_view().cast()?;
        let largest = StoredMachineTerm::from_operand(
            SharedMachineIntegerTerm::literal(
                MachineIntegerType::UInt64,
                u128::from(i64::MAX.unsigned_abs()),
            )
            .operand_view(),
        )?;
        (wide
            && index_type == MachineIntegerType::Int64
            && compare(CompareRelation::LessEqual, part_end, &largest))
        .then_some(index)
    };
    let grows_at_its_end = || {
        compare(CompareRelation::LessEqual, part_start, start)
            && after(part_end).is_some_and(|next| compare(CompareRelation::Equal, &next, end))
            && (is_written(&element_at(part_end))
                || signed_end().is_some_and(|index| {
                    is_written(
                        &part
                            .base()
                            .offset_by_typed_elements(index, width, false, true),
                    )
                }))
    };
    let grows_at_its_start = || {
        compare(CompareRelation::LessEqual, end, part_end)
            && after(start).is_some_and(|next| compare(CompareRelation::Equal, &next, part_start))
            && is_written(&element_at(start))
    };
    width == part.element_width() && (grows_at_its_end() || grows_at_its_start())
}

/// Whether every byte of `range` that holds a value is initialized in
/// `memory`; see the module comment.
pub(super) fn memory_range_is_initialized(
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
    definitions: &[CompositeResourceDefinition],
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
        Asked::Returned(
            [state.resources(), entry.resources()],
            &Lender::new(state, definitions),
        ),
    )
}

/// What the holder of a range to be lent, folded or returned holds, with the
/// bodies of its folded resources opened when a range came out of one.
pub(in crate::kernel) struct Lender<'a> {
    resources: &'a ResourceContext,
    memory: &'a SymbolicMemory,
    definitions: &'a [CompositeResourceDefinition],
    point: ProgramPoint,
    opened: std::cell::OnceCell<Option<OpenedBodies>>,
}

/// The resources of a [`Lender`] with every body its facts decide opened.
struct OpenedBodies {
    resources: ResourceContext,
    /// Whether some unwritten bytes in them may have no clause here: a body
    /// that stayed folded, or one that could not be opened.
    hides_unwritten: bool,
}

impl<'a> Lender<'a> {
    pub(in crate::kernel) fn new(
        state: &'a ExecutionState,
        definitions: &'a [CompositeResourceDefinition],
    ) -> Self {
        Self {
            resources: state.resources(),
            memory: state.memory(),
            definitions,
            point: state.program_point(),
            opened: std::cell::OnceCell::new(),
        }
    }

    /// Whether `range` comes from an `uninitialized(...)` clause, or from a
    /// folded resource not known to supply it otherwise. A range held as it
    /// is costs one lookup, and nothing where no body may hold such bytes.
    fn supplies_without_a_value(&self, range: &MemoryRange, assumptions: &PureFactContext) -> bool {
        let required = ResourceFact::view_memory(range.clone());
        let no_value = |resources: &ResourceContext| {
            let (supplier, claims) = resources.supplier_and_claim(&required, assumptions)?;
            // Two abutting clauses compose to one range; the one that claims
            // written bytes still supplies its own part as such.
            let claimed = claims && !self.memory.holds_copied_unwritten();
            Some(composite_expansion::promises_no_value(supplier) && !claimed)
        };
        if range.base().base.is_local_block() || !self.resources.has_folded_composites() {
            return false;
        }
        if let Some(answer) = no_value(self.resources) {
            return answer;
        }
        if !self
            .definitions
            .first()
            .is_some_and(|definition| definition.beside_unwritten)
        {
            return false;
        }
        // The one held body named from the same base answers without the
        // others, as it does for the transfer.
        if let Some(answer) = self
            .resources
            .unique_owned_composite_with_pointer_argument(range.base())
            .and_then(|owner| {
                expand_composite_resource_fact(
                    self.resources,
                    owner,
                    self.definitions,
                    &self.point,
                    assumptions,
                )
            })
            .and_then(|opened| no_value(&opened))
        {
            return answer;
        }
        let Some(opened) = self.opened.get_or_init(|| self.open(assumptions)) else {
            return false;
        };
        no_value(&opened.resources).unwrap_or(opened.hides_unwritten)
    }

    /// `None` where no folded resource may hold unwritten bytes. The transfer
    /// that took a range from a folded resource opened the same bodies.
    fn open(&self, assumptions: &PureFactContext) -> Option<OpenedBodies> {
        let hides = |resources: &ResourceContext| {
            resources
                .composite_facts()
                .any(|fact| match fact.resource() {
                    Resource::Composite { name, .. } => {
                        family_may_hold_unwritten(name, self.definitions)
                    }
                    _ => false,
                })
        };
        if !hides(self.resources) {
            return None;
        }
        Some(
            match expand_all_composite_resource_facts(
                self.resources,
                self.definitions,
                &self.point,
                assumptions,
            ) {
                Some(resources) => OpenedBodies {
                    hides_unwritten: hides(&resources)
                        || resources
                            .facts()
                            .iter()
                            .any(composite_expansion::promises_no_value),
                    resources,
                },
                None => OpenedBodies {
                    resources: self.resources.clone(),
                    hides_unwritten: true,
                },
            },
        )
    }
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
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> bool {
    let held = [state.resources(), entry.resources()];
    let holder = Lender::new(state, definitions);
    let asked = Asked::Returned(held, &holder);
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

/// `head` with a written claim on each clause for an object of unknown size
/// that `entry` shows written. Such an object has no byte count to record, so
/// only its stored value says it was written, and a loop head forgets that.
/// The end of each pass must show what the head's clauses claim.
pub(in crate::kernel) fn with_opaque_objects_claimed_written(
    head: ExecutionState,
    entry: &ExecutionState,
    assumptions: &PureFactContext,
) -> ExecutionState {
    if entry.memory().holds_copied_unwritten() {
        return head;
    }
    let written: Vec<_> = entry
        .resources()
        .facts()
        .iter()
        .filter_map(ResourceFact::memory_own_range)
        .filter(|range| !range.claims_all_written())
        .filter(|range| {
            opaque_object_is_written(entry.memory(), &entry.memory_point(), range, assumptions)
                == Some(true)
                && padding_under_clause_is_written(entry, range, assumptions)
        })
        .map(|range| range.clone().claimed_written(true))
        .collect();
    if written.is_empty() {
        return head;
    }
    let mut resources = head.resources().clone();
    for range in &written {
        resources = resources.with_claimed_written(range);
    }
    head.with_resource_context(resources)
}

/// `state` with each of `ranges` written that `known` shows written.
pub(in crate::kernel) fn with_bytes_written_as_in(
    state: ExecutionState,
    known: &ExecutionState,
    ranges: &[(Address, u32)],
    assumptions: &PureFactContext,
) -> ExecutionState {
    let mut memory = state.memory().clone();
    for (start, bytes) in ranges {
        let range = MemoryRange::of_access(start, crate::kernel::AccessExtent::Bytes(*bytes));
        let point = known.memory_point();
        if memory_range_is_initialized(known.memory(), &point, &range, None, None, assumptions) {
            memory = memory
                .with_padding_written_under_every_name(start, *bytes, assumptions)
                .with_initialized_object(start, *bytes);
        }
    }
    state.viewing_memory_at_point(memory)
}

/// Whether every byte the first state records as written still is in the
/// second, by its record or by the clause that holds it. A local's record says
/// all: a struct assignment that leaves its padding unwritten ends the record
/// and not the claim of a clause that lends the local.
pub(in crate::kernel) fn loop_body_keeps_written_records(
    head: &ExecutionState,
    end: &ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    end.memory()
        .keeps_initialization_of(head.memory(), |start, bytes| {
            let literal = |value: u32| {
                KernelTerm::machine_word(MachineIntegerType::UInt64, u128::from(value))
            };
            let range = MemoryRange::new_wide(start.clone(), &literal(0), &literal(bytes), 1);
            !start.base.is_local_block() && one_clause_claims_written(end, &range, assumptions)
        })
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
    Lent(Option<&'a Lender<'a>>),
    /// Handed back by a function that holds the first resources and held the
    /// second at its entry.
    Returned([&'a ResourceContext; 2], &'a Lender<'a>),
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

/// The bytes a range may span: to the end of any object when its length is
/// known only at the call.
fn widest_span(range: &MemoryRange) -> u32 {
    range.constant_byte_count().unwrap_or_else(|| {
        let offset = range
            .start_pointer()
            .offset
            .as_const()
            .and_then(|at| u32::try_from(at).ok());
        u32::MAX - offset.unwrap_or(0)
    })
}

/// Whether the record may call bytes at `start` unwritten, by the address as
/// written and without asking which other pointers equal it.
fn own_storage_is_tracked(
    memory: &SymbolicMemory,
    start: &Address,
    tracked_width: u32,
    heap_width: u32,
    assumptions: &PureFactContext,
) -> bool {
    (start.base.is_local_block() && memory.has_block(&start.base))
        || memory.may_read_uninitialized_object(start, tracked_width)
        || memory.is_uninitialized_heap_address(start, heap_width, assumptions)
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
    let heap_width = widest_span(range);
    // A call's input is apart from unwritten bytes as a read of it would be:
    // by the caller's clause that supplies it.
    let meets_unwritten = || {
        let (Some(bytes), Asked::Lent(Some(Lender { resources, .. }))) = (bytes, asked) else {
            return match asked {
                Asked::Lent(Some(Lender {
                    resources: caller, ..
                })) => super::unwritten_overlap::input_may_meet_unwritten_object(
                    memory,
                    range,
                    caller,
                    assumptions,
                ),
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
        Asked::Returned(held, _) => Some(held),
        Asked::Lent(_) | Asked::Copied => None,
    };
    let came_without_a_value = match asked {
        Asked::Lent(Some(lender)) | Asked::Returned(_, lender) => {
            lender.supplies_without_a_value(range, assumptions)
        }
        Asked::Lent(None) | Asked::Copied => false,
    };
    let recorded = match asked {
        Asked::Returned(resources, _) => {
            super::unwritten_overlap::returned_range_may_meet_unwritten_object_elsewhere(
                memory,
                resources,
                range,
                assumptions,
            )
        }
        Asked::Lent(_) | Asked::Copied => meets_unwritten(),
    };
    came_without_a_value
        || recorded
        || memory.is_uninitialized_heap_address(&start, heap_width, assumptions)
        || super::unwritten_overlap::range_may_meet_unwritten_object(
            memory,
            range,
            returned_by,
            assumptions,
        )
        // An equal pointer matters only where some storage may be unwritten.
        || (memory.may_hold_unwritten_storage()
            && super::unwritten_overlap::spellings_on_its_line(&start, assumptions)
                .iter()
                .skip(1)
                .any(|alias| {
                    // The question above placed the objects of the range's block.
                    memory.written_block_may_be_uninitialized(alias, heap_width)
                        || (alias.base != start.base
                            && memory.written_storage_may_be_uninitialized(alias, heap_width))
                }))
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

/// The bytes of a range written `[i, i + c)` for a constant `c`. A sum that
/// wraps ends the range before its start, so it holds none of them.
fn byte_count_past_start(range: &MemoryRange) -> Option<u32> {
    let (start, end) = range.retained_bounds();
    let (_, MachineBinaryOp::Add, [base, added]) = end.operand_view().binary()? else {
        return None;
    };
    let root = |view| KernelTerm::retained_machine_operand(range.kind().machine_format(), view);
    let same = crate::kernel::shared_machine_syntax_equal(&root(base), &root(start.operand_view()));
    let (_, bits) = added.written_literal_bits()?;
    let count = i32::try_from(bits)
        .ok()
        .filter(|count| same && *count > 0)?;
    (count as u32).checked_mul(range.element_width())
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
    if let Some(written) = opaque_object_is_written(memory, point, range, assumptions) {
        return written;
    }
    let start = range.start_pointer();
    let bytes = range
        .constant_byte_count()
        .or_else(|| byte_count_past_start(range));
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
    longest_constant_range(range, assumptions).is_some_and(|longest| {
        longest.constant_byte_count() == Some(0)
            || check_range_initialization(memory, point, &longest, None, assumptions, asked)
    })
}

/// The longest range of constant length the facts allow `range` to be, from
/// the first element they allow it.
fn longest_constant_range(
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<MemoryRange> {
    let (first, end) = super::unwritten_overlap::byte_bounds(range, assumptions)?;
    // A range's bounds are signed 32-bit indices.
    let length = i32::try_from(end.saturating_sub(first).max(0)).ok()?;
    let length = u32::try_from(length).ok()?;
    // Both bounds are whole elements, and evidence is kept per element.
    let width = range.element_width();
    let offset = AddressOffset::add(range.base().offset.clone(), AddressOffset::constant(first));
    Some(MemoryRange::new_with_element_width(
        range.base().with_offset(offset),
        &KernelTerm::int32_literal(0),
        &KernelTerm::int32_literal(length / width),
        width,
    ))
}

/// Whether every value in an object whose size depends on a type parameter was
/// written, asked field by field; `None` for any other range. A value of the
/// abstract type has no byte count, so the evidence for it is the value stored
/// at its address or a `defined` fact about it.
fn opaque_object_is_written(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    range: &MemoryRange,
    assumptions: &PureFactContext,
) -> Option<bool> {
    use crate::kernel::AccessExtent;
    let value_is_written = |at: &Address, value_type: ProgramType| {
        (match AccessExtent::of_type(value_type) {
            AccessExtent::Bytes(bytes) => written(memory, at, bytes, assumptions),
            AccessExtent::Object(_) => super::unwritten_overlap::base_spellings(at, assumptions)
                .iter()
                .filter_map(|at| memory.known_value(at))
                .any(|value| value.program_type() == value_type),
        }) || assumptions.has_memory_read_defined_evidence(memory, point, at, value_type)
    };
    let start = range.start_pointer();
    // A layout is itself a type of unknown size, so its fields are asked first.
    let Some(layout) = range.symbolic_object() else {
        let parameter = range.parameter_object()?;
        return Some(value_is_written(&start, ProgramType::Parameter(parameter)));
    };
    Some(
        (0..layout.field_count())
            .filter(|field| !range.holes().contains(field))
            // A field with no value type is storage the layout reserves.
            .filter_map(|field| Some((field, layout.field_type(field)?)))
            .all(|(field, value_type)| {
                let at = start.offset_by_layout(layout.field_offset(field));
                value_is_written(&at, value_type)
            }),
    )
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
/// `ensures defined(p[k])`. The bytes may also have been written at other
/// widths, as a struct is by a write of each byte and an array of bytes by a
/// write of each field: those pieces are taken in order, each the widest there
/// is at its place.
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
    let is_written = |element: &Address, width: u32| {
        let names = || super::unwritten_overlap::spellings_on_its_line(element, assumptions);
        written(memory, element, width, assumptions)
            || super::unwritten_overlap::bytes_are_written(memory, &names(), width, assumptions)
            || element_types_of_width(width).iter().any(|value_type| {
                assumptions.has_memory_read_defined_evidence(memory, point, element, *value_type)
            })
    };
    if (0..bytes / width).all(|index| is_written(&start.offset_by_bytes(index * width), width)) {
        return true;
    }
    if bytes > DEFINED_EVIDENCE_ELEMENT_LIMIT * 8 {
        return false;
    }
    let mut at = 0;
    while at < bytes {
        let piece = start.offset_by_bytes(at);
        let wide_element = (width > 8 && at.is_multiple_of(width)).then_some(width);
        let Some(length) = wide_element
            .into_iter()
            .chain([8, 4, 2, 1])
            .find(|length| *length <= bytes - at && is_written(&piece, *length))
        else {
            return false;
        };
        at += length;
    }
    true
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

/// Each evaluated child's written segment with its range.
pub(in crate::kernel) fn child_segments<'a>(
    clauses: &'a [ResourceSpec],
    children: impl Iterator<Item = (usize, &'a MemoryRange)>,
) -> impl Iterator<Item = (&'a MemorySegment, &'a MemoryRange)> {
    children
        .filter_map(|(index, range)| Some((clauses.get(index)?.term().memory_segment()?, range)))
}
