//! External copies capture immutable typed bytes without allocating one cell per lane.
use super::*;
use crate::kernel::test_terms::*;

fn external(id: u64) -> Address {
    Address::new(
        AddressBase::ExternalArgument,
        scale_int32(int32_var(Variable(id)), 4),
    )
}
fn copy(memory: SymbolicMemory, target: &Address, source: &Address, count: u32) -> SymbolicMemory {
    memory
        .write_scalar_array_region(
            target,
            ProgramType::UInt32,
            count,
            ProgramValue::pointer(source.clone()),
            true,
            false,
            &PureFactContext::new(),
        )
        .unwrap()
}
fn typed_load(memory: &SymbolicMemory, pointer: &Address) -> ProgramValue {
    match memory.load(pointer) {
        ExpressionOutcome::Value(value) => value,
        _ => ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_exact_root(&canonical_load(
                crate::kernel::intern_memory(memory.clone()),
                pointer,
                crate::kernel::primitives::LoadKind::UInt32,
            ))
            .expect("a selected uint32 read"),
        ),
    }
}

#[test]
fn external_array_read_is_not_a_reserved_variable_occurrence() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = external(932_000);
    let target = external(932_001);
    let memory = copy(SymbolicMemory::new(), &target, &source, 1_000_000);
    let ProgramValue::UInt32(read) = typed_load(&memory, &target.offset_by_bytes(4)) else {
        panic!("copied scalar read");
    };
    // A legacy alias for a read is not an occurrence in the copied bytes.
    // Substitution must not turn that alias into a write to the array.
    let variable = crate::kernel::load_variable_for_term(&read.export_written_word().unwrap())
        .unwrap()
        .0;
    let previous = typed_load(&memory, &target);
    let following = typed_load(&memory, &target.offset_by_bytes(8));
    let (changed, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::kernel::reasoning::substitute_bitvector_variable_in_memory(
            &memory,
            variable,
            &crate::kernel::test_terms::int32_literal(23),
        )
    });
    assert_eq!(
        typed_load(&changed, &target.offset_by_bytes(4)),
        ProgramValue::UInt32(read)
    );
    assert_eq!(typed_load(&changed, &target), previous);
    assert_eq!(typed_load(&changed, &target.offset_by_bytes(8)), following);
    assert!(work < 10_000, "{work}");
    assert_eq!(changed.cells.concrete().len(), 0);
}

#[test]
fn external_array_states_reject_invalid_storage_and_preserve_empty_semantics() {
    let source = external(934_000);
    let target = external(934_001);
    let context = PureFactContext::new();
    for (source, memory) in [
        (source.offset_by_bytes(1), SymbolicMemory::new()),
        (
            source.clone(),
            SymbolicMemory::new().store(
                source.clone(),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(1.into())),
            ),
        ),
        (
            Address::new("local:uninitialized".into(), AddressOffset::constant(0)),
            SymbolicMemory::new().with_block("local:uninitialized", 16),
        ),
        (Address::null(), SymbolicMemory::new()),
    ] {
        assert!(
            memory
                .write_scalar_array_region(
                    &target,
                    ProgramType::UInt32,
                    4,
                    ProgramValue::pointer(source),
                    true,
                    false,
                    &context
                )
                .is_err()
        );
    }
    assert_eq!(
        copy(SymbolicMemory::new(), &target, &source, 0),
        SymbolicMemory::new()
    );
    assert!(
        SymbolicMemory::new()
            .write_scalar_array_region(
                &target,
                ProgramType::UInt32,
                0,
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    1u32.into()
                )),
                true,
                false,
                &context
            )
            .is_err()
    );
}

#[test]
fn external_array_copy_representatives_cover_source_and_destination_stem_cancellation() {
    use crate::kernel::primitives::{CellRun, IndexIntervals, RunValueMode};
    let _session = crate::kernel::VerificationSession::enter();
    let source = external(938_000).offset_by_bytes(0);
    let destination = external(938_001);
    let shifted = |p: &Address, shift| {
        p.with_offset(AddressOffset::add(
            p.offset.clone(),
            AddressOffset::constant(shift),
        ))
    };
    for (source_shift, target_shift) in [(-4, -8), (-8, -4), (0, -4), (-4, 0)] {
        let source = shifted(&source, source_shift);
        let target = shifted(&destination, target_shift);
        let run = CellRun::new_with_mode(
            target,
            4,
            ProgramType::UInt32,
            8,
            crate::kernel::intern_memory(SymbolicMemory::new()),
            RunValueMode::Copy {
                source_base: source,
            },
            IndexIntervals::default(),
        );
        let representatives = crate::kernel::reasoning::run_shape_representatives(&run).unwrap();
        assert!(representatives.contains(&0));
        for shift in [source_shift, target_shift] {
            if shift < 0 {
                assert!(representatives.contains(&((-shift / 4) as u32)));
            }
        }
        let memory = SymbolicMemory::new();
        let mut cells = (*memory.cells).clone();
        cells.add_run(run);
        assert_eq!(
            cells.map_cells(
                |p, v| (p.clone(), v.clone()),
                |p, v| (p.clone(), v.clone()),
                |_| None
            ),
            cells
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/external_array_tests.rs");
}
