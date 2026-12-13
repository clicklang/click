// Scaling tests of `src/kernel/primitives/memory_state.rs` (module `local_variable_spelling_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{binary_root, int32_literal, int32_value, int32_var};

// The held-term index answers from the locals that hold the variable, so
// declaring more unrelated locals adds no work.
#[test]
fn local_variable_spelling_work_does_not_grow_with_declared_slots() {
    for size in [4usize, 16, 64, 256, 1024] {
        let state = (0..size).fold(ExecutionState::new(), |state, index| {
            scalar(
                state,
                &format!("noise_{index:04}"),
                crate::kernel::test_terms::int32_literal_value(0),
            )
        });
        let (name, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.local_name_holding_bitvector_variable(Variable(971_011))
        });
        assert_eq!(name, None);
        assert!(
            work <= 2,
            "size {size}: {work} work must not scale with unrelated slots"
        );
    }
}

#[test]
fn names_holding_a_count_visit_only_its_written_application() {
    let _session = crate::kernel::VerificationSession::enter();
    let call = |index| {
        SharedPureApplication::intern(
            "held_bytes".into(),
            vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_literal_value(index),
            )],
        )
    };
    let wanted = OldMachineTerm::PureApplicationCount(call(0));
    for size in [4, 16, 64, 256] {
        let mut state = ExecutionState::new().with_local(
            "wanted",
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                wanted.clone(),
            )),
        );
        for index in 1..=size {
            state = state.with_retained_local(
                format!("other_{index}"),
                ExecutionValue::Shared(KernelTerm::application_count(&call(index))),
            );
        }
        let (names, work) = crate::instrumentation::measure_deterministic_work(|| {
            state
                .locals()
                .names_holding_integer(&wanted)
                .collect::<Vec<_>>()
        });
        assert_eq!(names, [&BindingName::from("wanted")]);
        assert!(work <= 2, "{size} other counts: {work}");
    }
}

#[test]
fn local_name_index_borrows_the_shape_of_an_observed_fold() {
    use std::hash::{DefaultHasher, Hash, Hasher};

    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let ty = KernelType::Program(ProgramType::Int32);
    let [accumulator, item, end] = [971_040, 971_041, 971_042].map(Variable);
    let literal = KernelTerm::int32_literal;
    let name = BindingName::from("wanted");
    for size in [4, 16, 64] {
        let mut body = KernelTerm::variable(ty.clone(), accumulator);
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [body, KernelTerm::variable(ty.clone(), item)],
            );
        }
        let fold = crate::kernel::KernelFold::new(
            crate::kernel::KernelFoldIndex::Int32,
            accumulator,
            item,
            [
                literal(0),
                KernelTerm::variable(ty.clone(), end),
                literal(1),
                body,
            ],
        )
        .unwrap()
        .into_term();
        let exports = KernelTermExport::machine_export_count();
        let observation = SharedMachineIntegerTerm::from_shared(format, fold.clone()).unwrap();
        let selected = KernelTerm::machine_observation_leaf(format, observation.clone());
        assert!(!observation.has_boxed_operand());
        let state = (0..size).fold(ExecutionState::new(), |state, index| {
            state.with_local(
                format!("unrelated_{index}"),
                crate::kernel::test_terms::int32_literal_value(index),
            )
        });
        let (fingerprint, work) = crate::instrumentation::measure_deterministic_work(|| {
            held_kernel_term_fingerprint(&selected)
        });
        assert_eq!(fingerprint, held_kernel_term_fingerprint(&fold));
        assert!(fingerprint.is_some());
        assert!(work <= 4, "{size} layers: {work} work");
        let state = state.with_retained_local(name.clone(), selected.clone().into());
        let (names, work) = crate::instrumentation::measure_deterministic_work(|| {
            state
                .locals()
                .names_holding_kernel_integer(&selected)
                .collect::<Vec<_>>()
        });
        assert_eq!(names, [&name]);
        assert!(work <= 8, "{size} locals: {work} work");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());

        let stored = StoredMemoryValue::from(ExecutionValue::Shared(selected));
        let bare = StoredMemoryValue::from(ExecutionValue::Shared(fold));
        let hash = |value: &StoredMemoryValue| {
            let mut hash = DefaultHasher::new();
            value.hash(&mut hash);
            hash.finish()
        };
        assert!(stored == bare);
        assert!(stored.cmp(&bare).is_eq());
        assert_eq!(hash(&stored), hash(&bare));

        let cell = SymbolicMemory::local_pointer("observed_fold_cell");
        let before = SymbolicMemory::new().with_block(cell.base.clone(), 4u32);
        let mut after = before.clone();
        // Seed the cell directly so the debug store-width checker does not
        // fill the compatibility cache before the recording reader runs.
        Arc::make_mut(&mut after.cells).insert_retained(cell, stored);
        assert_eq!(
            after.changed_cell_integer_fingerprints(Some(&before)),
            [fingerprint.unwrap()]
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observation.has_boxed_operand());
    }
}

#[test]
fn local_variable_spelling_does_not_traverse_unrelated_symbolic_values_or_heap_runs() {
    let variable = Variable(971_012);
    for depth in [4usize, 16, 64, 256, 1024] {
        let nested = (0..depth).fold(int32_var(variable), |term, _| {
            binary_root!(Int32, Add, int32_literal(0), term)
        });
        let state = scalar(ExecutionState::new(), "noise", int32_value(nested));
        let base = Address::new("unrelated-heap".into(), AddressOffset::constant(0));
        let memory = state.memory().clone().with_seeded_cells(
            base,
            4,
            ProgramType::Int32,
            0,
            1_000_000,
            SymbolicMemory::new().into(),
        );
        let state = state.with_memory(memory);
        let (name, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.local_name_holding_bitvector_variable(variable)
        });
        assert_eq!(
            name, None,
            "a variable inside an expression is not the held scalar atom"
        );
        assert!(
            work <= 2,
            "depth {depth}: {work} work; only the index lookup participates"
        );
    }
}

#[test]
fn declaration_reference_and_shadow_lookup_are_indexed() {
    for size in [1u32, 16, 256] {
        let owner = LocalFunctionId::new(None, "indexed".into());
        let mut locals = LocalEnvironment::new();
        let mut shadowed = Vec::new();
        for ordinal in 0..size {
            let noise = LocalBindingId::new(
                owner.clone(),
                false,
                ordinal * 2,
                Some(format!("noise_{ordinal}")),
            );
            locals.set(noise, int32(0));
            let selected = LocalBindingId::new(
                owner.clone(),
                false,
                ordinal * 2 + 1,
                Some("selected".into()),
            )
            .with_scope_depth(ordinal);
            locals.set(selected.clone(), int32(ordinal));
            shadowed.push(selected);
        }
        let (_, work) = crate::persistent::measure_persistent_work(|| {
            assert_eq!(
                locals.get("selected").unwrap().native().as_ref(),
                &int32(size - 1)
            );
            assert_eq!(
                locals.get(shadowed[0].clone()).unwrap().native().as_ref(),
                &int32(0)
            );
        });
        assert!(
            work <= 6 * (size.ilog2() as usize + 1) + 12,
            "{size}: {work}"
        );
        if size > 1 {
            locals.remove(shadowed.pop().unwrap());
            assert_eq!(
                locals.get("selected").unwrap().native().as_ref(),
                &int32(size - 2)
            );
        }
    }
}
