// Scaling tests of `src/kernel/primitives/memory_state.rs` (module `havoc_identity_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_var, scaled_int32_root};

#[test]
fn the_store_width_check_keeps_selected_count_payloads_cold() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = SymbolicMemory::local_pointer("stored_count");
    let format = MachineIntegerType::UInt64;
    let mut samples = Vec::new();
    for arity in [4, 16, 64] {
        let application = SharedPureApplication::intern(
            "stored_width_count".into(),
            (0..arity)
                .map(|index| {
                    PureFunctionArgument::Value(crate::kernel::test_terms::int32_literal_value(
                        index,
                    ))
                })
                .collect(),
        );
        let root = KernelTerm::application_count(&application);
        let observation = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
        let selected = KernelTerm::machine_observation_leaf(format, observation.clone());
        let before = SymbolicMemory::new().with_block(pointer.base.clone(), 8);
        let exports = KernelTermExport::machine_export_count();
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            before
                .clone()
                .store_retained(pointer.clone(), ExecutionValue::Shared(selected))
        });
        assert!(after.cells.concrete().contains_key(&pointer));
        assert!(!before.cells.concrete().contains_key(&pointer));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());
        assert!(!application.has_native_call_output());
        samples.push(work);

        let mistagged = root.with_machine_observation_type(MachineIntegerType::Int32);
        let value = StoredMemoryValue::from(ExecutionValue::Shared(mistagged));
        assert!(value.store_width_mismatch().is_some());
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

#[test]
fn havoc_offset_identity_reads_a_count_without_opening_its_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    for arity in [4, 16, 64] {
        let application = SharedPureApplication::intern(
            "havoc_count".into(),
            (0..arity)
                .map(|index| {
                    PureFunctionArgument::Value(crate::kernel::test_terms::int32_literal_value(
                        index,
                    ))
                })
                .collect(),
        );
        let format = MachineIntegerType::UInt64;
        let root = KernelTerm::application_count(&application);
        let exports = KernelTermExport::machine_export_count();
        let observation = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        let selected = KernelTerm::machine_observation_leaf(format, observation.clone());
        assert!(!observation.has_boxed_operand());
        let index = SharedMachineIntegerTerm::from_shared(format, selected).unwrap();
        let offset = AddressOffset::int64_scaled(index.clone(), 4, true);
        let (identity, work) = crate::instrumentation::measure_deterministic_work(|| {
            write_havoc_identity(
                String::new(),
                vec![HavocIdentityTask::PointerOffset(offset)],
            )
        });
        assert_eq!(identity, format!("os(tpcount{};,oc4;)", application.id()));
        assert!(work <= 4, "{arity} arguments: {work} work");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!index.has_boxed_operand());
        assert!(!observation.has_boxed_operand());
        assert!(!application.has_native_call_output());
    }
}

#[test]
fn call_havoc_checks_retained_cell_width_without_opening_the_payload() {
    let at = |offset| {
        Address::new(
            "local:retained-havoc".into(),
            AddressOffset::constant(offset),
        )
    };
    let facts = PureFactContext::new();
    let cell = at(16);
    let inside = at(23);
    let beyond = at(24);
    let range = MemoryRange::new_with_element_width(
        inside.clone(),
        crate::kernel::MachineOperandView::Old(&0u32.into()),
        crate::kernel::MachineOperandView::Old(&1u32.into()),
        1,
    );
    let ranges = std::slice::from_ref(&range);
    let mut samples = Vec::new();
    let _session = crate::kernel::VerificationSession::enter();
    for arity in [4, 16, 64] {
        let application = SharedPureApplication::intern(
            "stored_havoc_count".into(),
            (0..arity)
                .map(|index| {
                    PureFunctionArgument::Value(crate::kernel::test_terms::int32_literal_value(
                        index,
                    ))
                })
                .collect(),
        );
        let format = MachineIntegerType::UInt64;
        let observation = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTerm::application_count(&application),
        )
        .unwrap();
        let selected = KernelTerm::machine_observation_leaf(format, observation.clone());
        let mut before = SymbolicMemory::new().with_block(cell.base.clone(), 32);
        // Isolate the width readers from the store's debug term-width checker.
        Arc::make_mut(&mut before.cells).insert_retained(
            cell.clone(),
            StoredMemoryValue::from(ExecutionValue::Shared(selected)),
        );
        let exports = KernelTermExport::machine_export_count();
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(before.stored_bytes_overlap(&inside, 1));
            assert!(!before.stored_bytes_overlap(&beyond, 1));
            let after =
                before
                    .clone()
                    .with_call_memory_havoc(Variable(944_025), ranges, &facts, None);
            assert!(after.matches_call_memory_havoc_result(&before, ranges, &facts, None));
            after
        });
        assert!(!after.stored_bytes_overlap(&inside, 1));
        assert!(before.stored_bytes_overlap(&inside, 1));
        assert!(after.has_initialized_bytes_at(&cell, 8));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());
        assert!(!application.has_native_call_output());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 8),
        "{samples:?}"
    );
}

#[test]
fn havoc_write_set_identity_scales_near_linearly_with_term_size() {
    let samples = [32, 64, 128, 256]
        .into_iter()
        .map(|depth| {
            let range = range(depth, 1);
            let (identity, work) = crate::instrumentation::measure_deterministic_work(|| {
                memory_havoc_write_set_identity(std::slice::from_ref(&range))
            });
            assert!(!identity.is_empty());
            assert!(work > 0);
            (depth, work)
        })
        .collect::<Vec<_>>();
    assert!(
        samples
            .windows(2)
            .all(|pair| pair[1].1 <= pair[0].1.saturating_mul(3)),
        "havoc identity work grew faster than near-linearly: {samples:?}"
    );
}

#[test]
fn call_frame_retains_a_view_without_scanning_other_views() {
    let pointer = |index| {
        Address::new(
            AddressBase::ExternalArgument,
            scaled_int32_root(int32_var(Variable(index)), 1),
        )
    };
    let target = pointer(900_000);
    let before = SymbolicMemory::new();
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [4u64, 16, 64, 256] {
        let mut residual = ResourceContext::new();
        for index in 0..count {
            residual = residual.unchecked_with_fact(ResourceFact::view_memory(
                MemoryRange::new_with_element_width(
                    pointer(900_000 + index),
                    crate::kernel::MachineOperandView::Old(&0u32.into()),
                    crate::kernel::MachineOperandView::Old(&4u32.into()),
                    1,
                ),
            ));
        }
        let (recorded, work) = crate::instrumentation::measure_deterministic_work(|| {
            let kept = CallKeptOwnership::new(
                residual.clone(),
                CallKeptRanges::new(ResourceContext::new(), Vec::new(), None),
                &assumptions,
            );
            let after = before.clone().with_call_memory_havoc(
                Variable(950_000 + count),
                &[MemoryRange::unnamed_footprint()],
                &assumptions,
                Some(&kept),
            );
            let recorded = CallKeptRanges::recorded_on(&after).unwrap();
            assert!(recorded.holds_access(&target, 4, &assumptions));
            assert!(!recorded.holds_access(&pointer(999_999), 4, &assumptions));
            recorded
        });
        assert!(
            recorded.contains_range(&MemoryRange::new_with_element_width(
                target.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&4u32.into()),
                1
            ))
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 3 + 128),
        "call frame scanned views: {samples:?}"
    );
}
