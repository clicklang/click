use super::*;

#[test]
fn cross_width_observation_registration_keeps_shared_prefixes() {
    use crate::kernel::{KernelType, MachineBinaryOp};
    let mut measurements = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982402));
        let mut classes = TermClasses::default();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::arithmetic_binary(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                )
                .unwrap();
                let observed = MachineIntegerType::Int32;
                let operand = SharedMachineIntegerTerm::from_shared(
                    observed,
                    root.with_machine_observation_type(observed),
                )
                .unwrap();
                let observation = IntegerTerm::Machine(operand.clone());
                let first = classes.intern_integer(&observation);
                let second = classes.intern_integer(&observation);
                assert_eq!(classes.root(first), classes.root(second));
                assert!(!operand.has_boxed_operand());
            }
        });
        measurements.push((size, work));
    }
    for [(small, sw), (large, lw)] in measurements.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{measurements:?}");
    }
}

#[test]
fn comparison_nodes_reuse_shared_prefixes() {
    use crate::kernel::{CompareRelation, KernelType, MachineBinaryOp, MachineOperandView};
    let mut measurements = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982414));
        let right =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982415));
        let mut classes = TermClasses::default();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::arithmetic_binary(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                )
                .unwrap();
                let observation =
                    SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                let operands = [
                    observation.operand_view(),
                    MachineOperandView::Shared(&right),
                ];
                let first =
                    classes.machine_comparison_node(format, CompareRelation::LessEqual, operands);
                let second =
                    classes.machine_comparison_node(format, CompareRelation::LessEqual, operands);
                assert_eq!(classes.root(first), classes.root(second));
                assert!(!classes.knows_machine_comparison(
                    format,
                    CompareRelation::LessEqual,
                    operands,
                    true
                ));
                assert!(classes.admit_machine_comparison(
                    format,
                    CompareRelation::LessEqual,
                    operands,
                    true
                ));
                assert!(classes.knows_machine_comparison(
                    format,
                    CompareRelation::LessEqual,
                    operands,
                    true
                ));
                assert!(!classes.knows_machine_comparison(
                    format,
                    CompareRelation::LessEqual,
                    operands,
                    false
                ));
                assert!(!observation.has_boxed_operand());
            }
        });
        measurements.push((size, work));
    }
    for [(small, sw), (large, lw)] in measurements.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{measurements:?}");
    }
}

#[test]
fn shared_cast_registration_and_readings_reuse_growing_prefixes() {
    use crate::kernel::{KernelType, MachineCastSpelling as E, MachineOperandView};
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(985201),
        );
        let mut classes = TermClasses::default();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let wide = KernelTerm::machine_cast_shared(
                    E::Generic,
                    MachineIntegerType::Int32,
                    MachineIntegerType::Int64,
                    root.clone(),
                );
                let observed = MachineOperandView::Shared(&wide)
                    .observe(MachineIntegerType::Int64)
                    .unwrap();
                let IntegerTerm::Machine(machine) = &observed else {
                    panic!("observation");
                };
                let read = observed.value_read();
                assert!(
                    matches!(read, IntegerTerm::Machine(value) if value.ty() == MachineIntegerType::Int32)
                );
                classes.intern_integer(&observed);
                assert!(!machine.has_boxed_operand());
                root = KernelTerm::machine_cast_shared(
                    E::Generic,
                    MachineIntegerType::Int64,
                    MachineIntegerType::Int32,
                    wide,
                );
                let narrowed = MachineOperandView::Shared(&root)
                    .observe(MachineIntegerType::Int32)
                    .unwrap();
                classes.intern_integer(&narrowed);
                let IntegerTerm::Machine(machine) = &narrowed else {
                    panic!("observation");
                };
                assert!(!machine.has_boxed_operand());
            }
        });
        samples.push((size, work));
    }
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn shared_read_registration_visits_each_distinct_prefix_once() {
    use crate::kernel::{
        KernelMemoryRead, KernelTermExport, LoadKind, MachineBinaryOp, ProgramPoint, SymbolicMemory,
    };
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let samples = [16usize, 64, 256].map(|depth| {
            let _session = crate::kernel::VerificationSession::enter();
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let cell = Address::symbolic(Variable(1_006_682));
            let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
            let read = KernelMemoryRead::at(point, &cell).scalar_operand(format, kind);
            let mut root = read.clone();
            for _ in 0..depth {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            let width = W::of_machine_type(format);
            let mut classes = TermClasses::default();
            let exports = KernelTermExport::machine_export_count();
            let (class, cold) = crate::instrumentation::measure_deterministic_work(|| {
                classes.intern_shared_machine(&root, width)
            });
            let (again, warm) = crate::instrumentation::measure_deterministic_work(|| {
                classes.intern_shared_machine(&root, width)
            });
            assert_eq!(class, again);
            assert!(!root.has_cached_machine_leaf());
            assert!(!read.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            (cold, warm)
        });
        for [(small, warm), (large, repeated)] in samples.array_windows() {
            assert!(*small > 0 && *large <= *small * 5, "{format:?} {samples:?}");
            assert_eq!(warm, repeated, "{format:?} {samples:?}");
        }
    }
}

#[test]
fn literal_shift_counts_keep_each_registration_local() {
    use crate::instrumentation::measure_deterministic_work as measure;
    use crate::kernel::{MachineOperandView as V, test_terms::machine_variable};
    use MachineIntegerType::{Int64, UInt64};
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = TermClasses::default();
        let shifts = |i: u64| {
            let x = machine_variable(UInt64, Variable(982100 + i));
            [Int64, UInt64].map(|ty| {
                KernelTerm::machine_binary_shared(
                    UInt64,
                    MachineBinaryOp::ShiftRight,
                    [x.clone(), KernelTerm::machine_word(ty, 59)],
                )
            })
        };
        let mut register = |pair: &[KernelTerm; 2]| {
            let [a, b] = graph.machine_classes(W::Bits64, pair.each_ref().map(V::Shared));
            assert_eq!(graph.root(a), graph.root(b));
        };
        for i in 0..size {
            register(&shifts(i));
        }
        let last = shifts(size);
        let (_, fresh) = measure(|| register(&last));
        let (_, warm) = measure(|| register(&last));
        assert!(
            fresh > 0 && fresh < 256 && warm < 32,
            "{size} {fresh} {warm}"
        );
    }
}

#[test]
fn shift_count_merge_fanout_and_warm_queries() {
    use crate::instrumentation::measure_deterministic_work as measure;
    use crate::kernel::{
        MachineOperandView as V,
        test_terms::{binary, machine_variable},
    };
    use MachineIntegerType::{UInt32, UInt64};
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let counts = [1, 2].map(|id| machine_variable(UInt32, Variable(id)));
        let mut graph = TermClasses::default();
        let pairs: Vec<_> = (0..size)
            .map(|i| {
                let value = machine_variable(UInt64, Variable(100 + i));
                counts
                    .each_ref()
                    .map(|n| binary(UInt64, MachineBinaryOp::ShiftLeft, value.clone(), n.clone()))
            })
            .collect();
        let register = |g: &mut TermClasses, pair: &[KernelTerm; 2]| {
            g.machine_classes(W::Bits64, pair.each_ref().map(V::Shared))
        };
        for pair in &pairs {
            let [a, b] = register(&mut graph, pair);
            assert_ne!(graph.root(a), graph.root(b));
        }
        let mut isolated = graph.clone();
        let (_, merge) =
            measure(|| isolated.add_machine_equality(W::Bits32, counts.each_ref().map(V::Shared)));
        assert!(merge < 96 * size as usize, "{size} uses cost {merge}");
        for pair in &pairs {
            let [a, b] = register(&mut isolated, pair);
            assert_eq!(isolated.root(a), isolated.root(b));
        }
        let (_, query) = measure(|| register(&mut isolated, &pairs[0]));
        assert!(
            query < 32,
            "one repeated query among {size} uses cost {query}"
        );
        let other = [3, 4].map(|id| machine_variable(UInt32, Variable(id)));
        let (_, unrelated) =
            measure(|| graph.add_machine_equality(W::Bits32, other.each_ref().map(V::Shared)));
        assert!(
            unrelated < 64,
            "unrelated merge among {size} uses cost {unrelated}"
        );
    }
}

#[test]
fn selected_read_registration_and_query_ignore_history_and_unrelated_versions() {
    use crate::instrumentation::measure_deterministic_work as measure;
    use crate::kernel::{
        ExecutionState, LoadKind, SymbolicMemory, eval::select_exact_scalar_cell,
        test_terms::int32_literal_value,
    };
    // Vary the depth of the path independently of the number of read
    // applications already registered on that path.
    for populate in [false, true] {
        let samples = [16, 64, 256].map(|count| {
            let _session = crate::kernel::VerificationSession::enter();
            let mut state = ExecutionState::new().with_memory(
                SymbolicMemory::new()
                    .with_block("local:written", 4)
                    .with_block("local:observed", 16),
            );
            let written = SymbolicMemory::local_pointer("written");
            let observed = SymbolicMemory::local_pointer("observed");
            let mut graph = TermClasses::default();
            let selected = |state: &ExecutionState| {
                let point = state.program_point().for_exact_read();
                let kind = LoadKind::UInt128;
                select_exact_scalar_cell(&point, &observed, kind, 16).written_read(kind)
            };
            for i in 0..count {
                if populate {
                    graph.intern_selected_read(&selected(&state));
                    graph.register_pending_loads();
                }
                let memory = state
                    .memory()
                    .clone()
                    .store(written.clone(), int32_literal_value(i));
                state = state.with_memory(memory);
            }
            let read = selected(&state);
            let mut register = || {
                let id = graph.intern_selected_read(&read);
                graph.register_pending_loads();
                graph.root(id)
            };
            let (class, cold) = measure(&mut register);
            let (again, warm) = measure(register);
            assert_eq!(class, again);
            (cold, warm)
        });
        for (cold, warm) in samples {
            assert!(
                cold > 0 && cold <= samples[0].0 + 16,
                "{populate} {samples:?}"
            );
            assert!(
                warm > 0 && warm <= samples[0].1 + 16,
                "{populate} {samples:?}"
            );
        }
    }
}
