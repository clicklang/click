#[test]
fn shared_machine_collector_dag_work_is_linear() {
    use crate::kernel::{KernelTerm, KernelType};
    let mut samples = Vec::new();
    for size in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(989981);
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let term =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            collect_integer_carrier_variables(&term, &mut variables);
            assert!(variables.is_empty());
            collect_integer_free_variables(&term, &mut variables);
            assert!(variables.is_empty());
            collect_integer_bound_identities(&term, &mut variables, &mut SeenTerms::default());
            assert!(variables.is_empty());
            collect_integer_bitvector_capture_variables(
                &term,
                &mut variables,
                &mut SeenTerms::default(),
            );
            assert_eq!(variables, BTreeSet::from([variable]));
            let (mut integers, mut machines) = Default::default();
            BinderVariables {
                integers: &mut integers,
                machines: &mut machines,
                seen: &mut SeenTerms::default(),
            }
            .integer(&term);
            assert!(integers.is_empty() && machines.is_empty());
            assert_eq!(
                collect_integer_scope_summary(&term, &mut Default::default()).max,
                variable.0
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn shared_scope_maximum_queries_do_not_reindex_growing_prefixes() {
    use crate::kernel::{KernelTerm, KernelType};
    let mut samples = Vec::new();
    for count in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(990000));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=count {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [
                        root.clone(),
                        KernelTerm::variable(
                            KernelType::Program(ProgramType::Int32),
                            Variable(990000 + index),
                        ),
                    ],
                );
                let term = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
                );
                // No per-query Integer memo survives: only syntax summaries may
                // be reused while proof/rewrite contexts change.
                assert_eq!(
                    collect_integer_scope_summary(&term, &mut Default::default()).max,
                    990000 + index
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 6, "{samples:?}");
    }
}

#[test]
fn shared_conversion_collectors_visit_common_integer_payloads_once() {
    use crate::kernel::KernelTerm;
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(990401);
        let mut common: SharedIntegerTerm = IntegerTerm::var(variable).into();
        for _ in 0..size {
            common = IntegerTerm::Add(common.clone(), common).into();
        }
        let mut importer = KernelTermImport::default();
        let mut root = importer
            .machine_arithmetic(format, &OldMachineTerm::constant(0))
            .unwrap();
        for index in 0..size {
            let conversion = OldMachineTerm::IntegerToMachine {
                destination: format,
                value: IntegerTerm::Add(
                    common.clone(),
                    IntegerTerm::constant_i64(index as i64).into(),
                )
                .into(),
            };
            let leaf = importer.machine_arithmetic(format, &conversion).unwrap();
            root = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [root, leaf]);
        }
        let term =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            collect_integer_bound_identities(&term, &mut variables, &mut SeenTerms::default());
            assert_eq!(variables, BTreeSet::from([variable]));
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 6, "{samples:?}");
    }
}

#[test]
fn count_argument_scope_shares_integer_inputs_across_written_arguments() {
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let variable = Variable(990407);
        let mut common: SharedIntegerTerm = IntegerTerm::var(variable).into();
        for _ in 0..size {
            common = IntegerTerm::Add(common.clone(), common).into();
        }
        let arguments = vec![PureFunctionArgument::Integer(common); size];
        let application = SharedPureApplication::intern("scope_bytes".into(), arguments);
        let count = KernelTerm::application_count(&application);
        let before = KernelTermExport::machine_export_count();
        let mut variables = BTreeSet::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            collect_bitvector_integer_variables(MachineOperandView::Shared(&count), &mut variables);
        });
        assert_eq!(variables, BTreeSet::from([variable]));
        assert!(!count.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn pointer_index_collectors_keep_cold_dags_shared() {
    use crate::kernel::{KernelTerm, KernelType};
    for ty in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let mut samples = Vec::new();
        for depth in [16, 64, 256] {
            let _session = VerificationSession::enter();
            let var = Variable(1007200);
            let mut root = KernelTerm::variable(KernelType::Program(ty.program_type()), var);
            for _ in 0..depth {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            let machine = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
            let offset = if ty == MachineIntegerType::Int32 {
                AddressOffset::int32_scaled(machine, 4)
            } else {
                AddressOffset::int64_scaled(machine, 8, ty == MachineIntegerType::UInt64)
            };
            let before = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut variables = BTreeSet::new();
                collect_pointer_offset_integer_variables(
                    &offset.clone(),
                    &mut variables,
                    &mut SeenTerms::default(),
                );
                assert!(variables.is_empty());
                collect_pointer_offset_capture_variables(
                    &offset.clone(),
                    &mut variables,
                    &mut SeenTerms::default(),
                );
                assert_eq!(variables, BTreeSet::from([var]));
                variables.clear();
                collect_pointer_offset_bitvector_variables(&offset.clone(), &mut variables);
                assert_eq!(variables, BTreeSet::from([var]));
                let (mut integers, mut machines) = Default::default();
                BinderVariables {
                    integers: &mut integers,
                    machines: &mut machines,
                    seen: &mut SeenTerms::default(),
                }
                .pointer_offset(&offset.clone());
                assert!(integers.is_empty() && machines.is_empty());
                assert_eq!(
                    collect_pointer_offset_scope_summary(&offset.clone(), &mut Default::default())
                        .max,
                    var.0
                );
            });
            assert_eq!(KernelTermExport::machine_export_count(), before);
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= pair[0] * 5, "{samples:?}");
        }
    }
}

#[test]
fn nested_call_slots_keep_each_variable_scope_without_opening_the_word() {
    use crate::kernel::WrittenWordSlot as Slot;
    let mut work = Vec::new();
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let [machine_variable, integer_variable, read_address] =
            [991021, 991022, 991023].map(Variable);
        let leaf = Slot::rewritten_argument(terms::int32_var(machine_variable)).unwrap();
        let mut nested = leaf;
        for _ in 0..depth {
            nested = Slot::untyped_call("nested_index".into(), [nested]);
        }
        let read = crate::kernel::WrittenMachineRead::named(
            ProgramPoint::starting_at(&SymbolicMemory::new()),
            Box::new(Address::symbolic(read_address)),
            LoadKind::Int32,
        );
        let call = KernelTerm::written_word_call(
            ty,
            "scoped_index".into(),
            [
                nested,
                Slot::IntegerConversion(
                    IntegerTerm::var(integer_variable).into(),
                    ty,
                    Default::default(),
                ),
                Slot::Read(read, Default::default()),
            ],
        );
        let selected = machine(call.clone(), ty);
        let expected = Expected {
            integer: set([integer_variable]),
            expression: set([machine_variable, integer_variable, read_address]),
            capture: set([machine_variable, read_address]),
            binders: (set([]), set([])),
            maximum: read_address.0,
        };
        assert!(!call.node().written_call_has_native_output());
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            check_pointer_index_collectors(&selected, &expected);
        });
        assert!(!call.node().written_call_has_native_output());
        work.push(cost);
    }
    assert!(
        work.windows(2)
            .all(|pair| pair[0] < pair[1] && pair[1] <= 5 * pair[0]),
        "{work:?}"
    );
}
