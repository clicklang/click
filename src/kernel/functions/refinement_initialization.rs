//! What a refinement owes about unwritten memory.
//!
//! A caller through a named contract supplies the memory that contract says
//! is initialized, and relies on what it says comes back initialized. The
//! implementation is checked as a call from such a caller: the contract's
//! `uninitialized(...)` inputs start unwritten, the implementation's plain
//! inputs must be initialized, and its outputs must leave every plain output
//! of the contract initialized.

use super::*;

fn mentions_unwritten_memory(interface: &FunctionContractInterface) -> bool {
    interface
        .resource_requires()
        .iter()
        .chain(interface.resource_ensures())
        .any(|resource| {
            resource
                .term()
                .memory_segment()
                .is_some_and(MemorySegment::is_uninitialized)
        })
}

/// Whether the facts leave some clause's condition open.
fn has_open_guard(
    interface: &FunctionContractInterface,
    entry: &ExecutionState,
    post: &ExecutionState,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> bool {
    let inputs = interface
        .resource_requires()
        .iter()
        .map(|spec| (spec, entry));
    let outputs = interface.resource_ensures().iter().map(|spec| {
        let state = match spec.state_source() {
            ResourceStateSource::Entry => entry,
            ResourceStateSource::Current | ResourceStateSource::Post => post,
        };
        (spec, state)
    });
    inputs.chain(outputs).any(|(spec, state)| {
        spec.guard().is_some_and(|guard| {
            evaluate_guarded_contract_condition_with_loop_entry(
                guard,
                state,
                Some(entry),
                assumptions,
                budget,
            )
            .is_none()
        })
    })
}

/// Only an exact match accepts a clause whose condition is open, and it pairs
/// the clauses in order over equal memory. Comparing each pair then answers
/// for either value of the condition.
fn clauses_agree_on_initialization(
    contract: &FunctionContractInterface,
    function: &FunctionContractInterface,
) -> bool {
    let supplies = |supplier: &[ResourceSpec], receiver: &[ResourceSpec]| {
        let unwritten = |spec: &ResourceSpec| {
            spec.term()
                .memory_segment()
                .is_some_and(MemorySegment::is_uninitialized)
        };
        supplier.len() == receiver.len()
            && supplier.iter().zip(receiver).all(|(supplier, receiver)| {
                !unwritten(supplier)
                        // What a contract only borrows keeps what was written.
                        || (unwritten(receiver) && supplier.role() == receiver.role())
            })
    };
    supplies(contract.resource_requires(), function.resource_requires())
        && supplies(function.resource_ensures(), contract.resource_ensures())
}

/// Whether `function` reads no memory `contract` leaves unwritten, and
/// returns initialized everything `contract` promises initialized.
#[allow(clippy::too_many_arguments)]
pub(super) fn refinement_preserves_initialization(
    contract: &FunctionContractInterface,
    function: &FunctionContractInterface,
    contract_entry: &ExecutionState,
    function_entry: &ExecutionState,
    contract_post: &ExecutionState,
    function_post: &ExecutionState,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<bool> {
    // A named contract must expose the same possible loss of initialization
    // as its implementation. Keep raw output coverage exact at this boundary.
    if !function.resource_transfer_rule.raw_outputs.is_empty()
        && function.resource_requires() != contract.resource_requires()
    {
        return Ok(false);
    }
    if !mentions_unwritten_memory(contract) && !mentions_unwritten_memory(function) {
        return Ok(true);
    }
    if [
        (contract, contract_entry, contract_post),
        (function, function_entry, function_post),
    ]
    .into_iter()
    .any(|(interface, entry, post)| has_open_guard(interface, entry, post, assumptions, budget))
    {
        return Ok(clauses_agree_on_initialization(contract, function));
    }
    let section = |interface: &FunctionContractInterface,
                   specs: &[ResourceSpec],
                   state: &ExecutionState,
                   budget: &mut ExecutionBudget| {
        evaluate_function_resource_context_with_metadata(
            state,
            specs,
            interface.composite_resource_definitions(),
            assumptions,
            budget,
        )
    };

    let Ok((_, supplied)) = section(
        contract,
        contract.resource_requires(),
        contract_entry,
        budget,
    )?
    else {
        return Ok(false);
    };
    // Clauses of one section hold separate memory, so a range inside a plain
    // input is initialized whatever the unwritten inputs' addresses are.
    let mut supplied_written = Vec::new();
    let mut supplied_unwritten = Vec::new();
    let mut memory = contract_entry.memory().clone();
    for (segment, range) in memory_clauses(contract.resource_requires(), &supplied) {
        if !segment.is_uninitialized() {
            supplied_written.push(range);
        } else {
            supplied_unwritten.push(range);
            memory = memory.with_uninitialized_object(
                range.start_pointer(),
                range
                    .constant_byte_count()
                    .unwrap_or(SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN),
            );
        }
    }

    let Ok((_, inputs)) = section(
        function,
        function.resource_requires(),
        function_entry,
        budget,
    )?
    else {
        return Ok(false);
    };
    let covered = |ranges: &[&MemoryRange], required: &MemoryRange| {
        ranges
            .iter()
            .any(|range| memory_range_covers(range, required, assumptions))
    };
    let entry = function_entry.clone().with_memory(memory);
    if call_initialization::call_input_initialization(
        &entry,
        &entry,
        None,
        function,
        inputs.iter().filter(|input| {
            input
                .memory_section()
                .is_none_or(|(_, range)| !covered(&supplied_written, range))
        }),
        assumptions,
        false,
    )
    .is_err()
    {
        return Ok(false);
    }

    let mut returned = entry.clone();
    if initialize_produced_memory(
        function_entry,
        function_post,
        function,
        &[],
        &ResourceContext::new(),
        &mut returned,
        assumptions,
        budget,
        false,
    )?
    .is_err()
    {
        return Ok(false);
    }
    returned.complete_staged_memory();
    let Ok((_, outputs)) = section(function, function.resource_ensures(), function_post, budget)?
    else {
        return Ok(false);
    };
    let initialized = memory_clauses(function.resource_ensures(), &outputs)
        .filter(|(segment, _)| !segment.is_uninitialized())
        .map(|(_, range)| range)
        .collect::<Vec<_>>();
    // What the contract supplied initialized stays so, unless the
    // implementation may hand some of it back unwritten.
    let returns_written_input_unwritten = outputs.iter().any(|output| {
        output.role == ResourceTransferRole::Produce
            && memory_clauses(function.resource_ensures(), std::slice::from_ref(output)).any(
                |(segment, range)| {
                    segment.is_uninitialized() && !covered(&supplied_unwritten, range)
                },
            )
    });
    let Ok((_, promised)) = section(contract, contract.resource_ensures(), contract_post, budget)?
    else {
        return Ok(false);
    };
    // What the contract only borrows comes back as its caller wrote it.
    if contract.borrows_memory_its_caller_may_have_written()
        && promised.iter().any(|output| {
            output.role == ResourceTransferRole::Borrow
                && memory_clauses(contract.resource_ensures(), std::slice::from_ref(output)).any(
                    |(segment, range)| {
                        segment.is_uninitialized()
                            && !borrowed_range_keeps_initialization(
                                &entry,
                                &returned,
                                range,
                                segment.value_runs(),
                                contract.composite_resource_definitions(),
                                assumptions,
                            )
                    },
                )
        })
    {
        return Ok(false);
    }
    Ok(memory_clauses(contract.resource_ensures(), &promised)
        .filter(|(segment, _)| !segment.is_uninitialized())
        .all(|(segment, range)| {
            // An output of unknown length leaves no initialization record.
            covered(&initialized, range)
                || (!returns_written_input_unwritten && covered(&supplied_written, range))
                || call_initialization::memory_range_is_initialized(
                    returned.memory(),
                    &returned.memory_point(),
                    range,
                    segment.value_runs(),
                    segment.padding(),
                    assumptions,
                )
        }))
}

/// The memory clauses of a resource section, each with its evaluated range.
fn memory_clauses<'a>(
    specs: &'a [ResourceSpec],
    facts: &'a [CheckedResourceFact],
) -> impl Iterator<Item = (&'a MemorySegment, &'a MemoryRange)> {
    facts.iter().filter_map(|fact| {
        let (index, range) = fact.memory_section()?;
        Some((specs.get(index)?.term().memory_segment()?, range))
    })
}
