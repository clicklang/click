use super::*;
use crate::kernel::test_terms::{float64_value, uint64_literal};

#[test]
fn match_payload_construction_reads_arms_without_walking_shared_bodies() {
    for size in [8, 32, 128] {
        let mut body = KernelTerm::variable(KernelType::Integer, Variable(991001));
        for _ in 0..size {
            body =
                KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![body.clone(), body])
                    .unwrap();
        }
        let scrutinee = KernelTermImport::default()
            .argument(&PureFunctionArgument::algebraic(tests::scrutinee()));
        let arms = (0..size)
            .map(|n| {
                (
                    KernelMatchArm {
                        variant: format!("arm{n}"),
                        bindings: vec![],
                        binding_names: Default::default(),
                    },
                    body.clone(),
                )
            })
            .collect();
        let before = KernelTermExport::machine_export_count();
        let (payload, work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelMatch::fixture(KernelType::Integer, scrutinee, arms).unwrap()
        });
        assert_eq!(payload.arms.len(), size);
        assert!(payload.arguments[1..].iter().all(|child| *child == body));
        assert_eq!(work, size + 1);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }
}

#[test]
fn pointer_match_addresses_reuse_the_observation_of_all_fields() {
    use crate::instrumentation::measure_deterministic_work as measure;

    let samples = [16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32.ptr();
        let input = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty); size]);
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&input);
        let bindings: Vec<_> = (0..size)
            .map(|i| {
                let value = ty.symbolic_binding(Variable(991_200 + i as u64)).unwrap();
                import.program_value(&value)
            })
            .collect();
        let body = bindings.last().unwrap().clone();
        let term = KernelMatch::test_arm(scrutinee, bindings, Default::default(), body).into_term();
        let (source, observe) = measure(|| PointerMatch::new(term.clone()));
        let address = source.pointer().address().clone();
        let (again, reuse) = measure(|| PointerMatch::new(term).pointer());
        assert_eq!(again.address(), &address);
        (observe, reuse)
    });
    for [(observe, reuse), (larger, warm)] in samples.array_windows() {
        assert!(*observe > 0 && *larger <= 5 * observe, "{samples:?}");
        assert_eq!(reuse, warm, "{samples:?}");
    }
}

#[test]
fn numeric_match_observation_walks_shared_bodies_once() {
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let mut body =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(991982));
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [body.clone(), body],
            );
        }
        let root = KernelMatch::fixture(
            KernelType::Program(format.program_type()),
            KernelTermImport::default()
                .argument(&PureFunctionArgument::algebraic(tests::scrutinee())),
            vec![(
                KernelMatchArm {
                    variant: "Box".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                body,
            )],
        )
        .unwrap()
        .into_term();
        let exports = KernelTermExport::machine_export_count();
        let (observed, work) = crate::instrumentation::measure_deterministic_work(|| {
            SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap()
        });
        assert!(observed.shared_operand().is_some());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 40 * size + 200, "size={size}, work={work}");
    }
}

#[test]
fn numeric_match_opaque_scrutinee_identity_keeps_exact_roots_and_shared_bodies() {
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut body =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(991983));
        for _ in 0..size {
            body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [body.clone(), body],
            );
        }
        // Each scrutinee has its own producer of one logical pointer.
        let scrutinee = || {
            let mut scrutinee = tests::scrutinee();
            scrutinee.node = AlgebraicTermNode::PureFunctionApplication {
                name: "opaque_model".into(),
                // The call itself is now structural. Keep a genuinely opaque
                // producer payload in its argument to exercise this boundary.
                arguments: vec![PureFunctionArgument::from(ProgramValue::Pointer(
                    Pointer::new(
                        Address::symbolic(Variable(991984)),
                        ProgramType::Int32.ptr(),
                    ),
                ))],
            };
            scrutinee
        };
        let make = || {
            KernelMatch::fixture(
                KernelType::Program(format.program_type()),
                KernelTermImport::default().argument(&PureFunctionArgument::algebraic(scrutinee())),
                vec![(
                    KernelMatchArm {
                        variant: "Box".into(),
                        bindings: vec![],
                        binding_names: Default::default(),
                    },
                    body.clone(),
                )],
            )
            .unwrap()
            .into_term()
        };
        let a = make();
        let b = make();
        assert_ne!(a, b, "opaque producer identities remain exact");
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(crate::kernel::shared_machine_syntax_equal(&a, &b));
            assert_eq!(
                crate::kernel::ExecutionValue::Shared(a.clone()),
                crate::kernel::ExecutionValue::Shared(b.clone())
            );
            assert_eq!(
                SharedMachineIntegerTerm::observe_shared(format, a).unwrap(),
                SharedMachineIntegerTerm::observe_shared(format, b).unwrap()
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 100 * size + 1000, "size={size}, work={work}");
    }
}

#[test]
fn nested_boolean_and_float_match_outputs_move_completed_arms_once() {
    for depth in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut import = KernelTermImport::for_exact_field_inputs();
        let source = import.algebraic(&KernelMatch::test_scrutinee(Vec::new()));
        for leaf in [
            ProgramValue::bool_constant(true),
            float64_value(uint64_literal(1 << 63)),
        ] {
            let ty = KernelType::Program(leaf.program_type());
            let mut root = import.argument(&PureFunctionArgument::from(leaf));
            for _ in 0..depth {
                let arm = KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: Vec::new(),
                    binding_names: Default::default(),
                };
                root = KernelMatch::fixture(ty.clone(), source.clone(), vec![(arm, root)])
                    .unwrap()
                    .into_term();
            }
            let (round_trip, work) = crate::instrumentation::measure_deterministic_work(|| {
                let output = KernelTermExport::default().argument(&root).unwrap();
                import.argument(&output)
            });
            assert_eq!(root, round_trip);
            assert!(work <= 40 * depth + 32, "depth={depth}, work={work}");
        }
    }
}
