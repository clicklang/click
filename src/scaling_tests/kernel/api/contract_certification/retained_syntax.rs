use super::*;
use crate::kernel::test_terms as roots;
#[test]
fn retained_syntax_comparison_visits_each_shared_pair_once() {
    let mut work = Vec::new();
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let prefix = || {
            let mut root = retained_leaf(7);
            for _ in 0..depth {
                root = KernelTerm::machine_binary_shared(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            condition(root)
        };
        let (left, right) = (prefix(), prefix());
        let exports = KernelTermExport::machine_export_count();
        let (equal, cost) =
            crate::instrumentation::measure_deterministic_work(|| conditions_equal(&left, &right));
        assert!(equal);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(cost);
    }
    for pair in work.windows(2) {
        assert!(pair[1] <= 4 * pair[0] + 32, "{work:?}");
    }
}

#[test]
fn algebraic_call_certification_visits_retained_numeric_pairs_once() {
    use crate::kernel::{AlgebraicTermNode, AlgebraicType, SharedPureApplication, Variable};
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let variable = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("T".into()),
            node: AlgebraicTermNode::Variable(Variable(995952)),
        };
        let build = || {
            let application = SharedPureApplication::intern_fixture(
                "length".into(),
                vec![A::algebraic(variable.clone())],
            );
            let mut root = crate::kernel::KernelTermImport::default()
                .machine_call(MachineIntegerType::UInt64, &application);
            for _ in 0..depth {
                root = KernelTerm::machine_binary_shared(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            AlgebraicTerm {
                algebraic_type: variable.algebraic_type.clone(),
                node: AlgebraicTermNode::PureFunctionApplication {
                    name: "wrap".into(),
                    arguments: vec![A::SharedMachine(
                        SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root)
                            .unwrap(),
                    )],
                },
            }
        };
        let (left, right) = (build(), build());
        let exports = KernelTermExport::machine_export_count();
        let (equal, work) =
            crate::instrumentation::measure_deterministic_work(|| algebraic_equal(&left, &right));
        assert!(equal);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 4 * pair[0] + 32, "{samples:?}");
    }
}

#[test]
fn numeric_call_certification_refuses_unsupported_float_syntax_without_exporting_it() {
    let mut previous = None;
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let format = crate::kernel::KernelFloatType::Float32;
        let mut source =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(995953));
        for _ in 0..depth {
            source = KernelTerm::float_negate(format, source).unwrap();
        }
        let application = crate::kernel::SharedPureApplication::intern_carried(
            "numeric_boundary".into(),
            vec![A::Value(crate::kernel::float32(source))],
            crate::kernel::DeclaredResultType::int32(),
        );
        let ty = MachineIntegerType::Int32;
        let root = crate::kernel::KernelTermImport::click_call_root(ty, &application);
        let observation =
            crate::kernel::SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
        let captured = KernelTerm::machine_observation_leaf(ty, observation);
        let operand = Operand::Shared(&captured);
        assert!(
            !Comparison::default().machine_operands_at_boundary(operand, operand, false, [true; 2])
        );
        let exports = KernelTermExport::float_export_count();
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            Comparison::default().machine(Operand::Shared(&root), operand)
        });
        assert!(!equal);
        assert_eq!(KernelTermExport::float_export_count(), exports);
        if let Some(previous) = previous {
            assert_eq!(work, previous, "refusal must not walk the float argument");
        }
        previous = Some(work);
    }
}

#[test]
fn integer_conversion_certification_keeps_boxed_refusal_without_exporting_the_operand() {
    use crate::kernel::IntegerTerm;
    let mut previous = None;
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut source = IntegerTerm::Variable(Variable(995954));
        for _ in 0..depth {
            source = IntegerTerm::Add(source.into(), IntegerTerm::constant_i64(1).into());
        }
        let root = roots::integer_to_machine(MachineIntegerType::Int32, source);
        let operand = Operand::Shared(&root);
        assert!(
            !Comparison::default().machine_operands_at_boundary(operand, operand, false, [true; 2])
        );
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            Comparison::default().machine_operands_at_boundary(
                operand,
                operand,
                false,
                [false, true],
            )
        });
        assert!(!equal);
        if let Some(previous) = previous {
            assert_eq!(work, previous, "refusal must not walk the Integer operand");
        }
        previous = Some(work);
        assert!(Comparison::default().machine(Operand::Shared(&root), Operand::Shared(&root)));
    }
}

#[test]
fn logical_argument_refusals_do_not_convert_growing_boolean_or_algebraic_trees() {
    use crate::kernel::{AlgebraicTermNode, AlgebraicType};
    let mut previous = None;
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let atom = crate::kernel::StoredConditionTerm::variable(Variable(995955));
        let mut condition = atom.clone();
        let variable = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("T".into()),
            node: AlgebraicTermNode::Variable(Variable(995956)),
        };
        let mut algebraic = variable.clone();
        for _ in 0..depth {
            condition = crate::kernel::StoredConditionTerm::boolean_if_raw(
                atom.clone(),
                condition,
                crate::kernel::StoredConditionTerm::constant(false),
            );
            algebraic = AlgebraicTerm {
                algebraic_type: variable.algebraic_type.clone(),
                node: AlgebraicTermNode::If {
                    condition: atom.clone(),
                    then_term: Box::new(algebraic),
                    else_term: Box::new(variable.clone()),
                },
            };
        }
        let boolean = condition.kernel_operand();
        let root = crate::kernel::KernelTermImport::default().algebraic(&algebraic);
        let native = A::Value(ProgramValue::of_stored_bool(condition));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!Comparison::default().call_argument(
                CallArgument::Shared(&boolean),
                CallArgument::Native(&native),
            ));
            assert!(!Comparison::default().mixed_algebraic(&root, &algebraic));
        });
        if let Some(previous) = previous {
            assert_eq!(work, previous, "refusal must not walk the logical payload");
        }
        previous = Some(work);
    }
}

#[test]
fn pointer_certification_visits_shared_address_dags_without_exporting_them() {
    use crate::kernel::{
        Address, KernelAddressOffset, Pointer, SharedAddress, SharedAddressOffset, SharedPointer,
    };
    let mut samples = Vec::new();
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut offset = KernelAddressOffset::Variable(Variable(995957))
            .into_shared()
            .unwrap();
        for _ in 0..depth {
            offset = SharedAddressOffset::add(offset.clone(), offset);
        }
        let base = Pointer::new(Address::null(), ProgramType::Int32Pointer).into_shared();
        let mut value = base.node().clone();
        value.address = SharedAddress::new(value.address.block(), offset);
        value.provenance = value.address.clone();
        let root = KernelTerm::shared_pointer_value(SharedPointer::new(value));
        let exports = KernelTermExport::machine_export_count();
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            Comparison::default()
                .call_argument(CallArgument::Shared(&root), CallArgument::Shared(&root))
        });
        assert!(equal);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples[1] <= 5 * samples[0] && samples[2] <= 5 * samples[1],
        "{samples:?}"
    );
}

#[test]
fn rewritten_pointer_widths_check_each_shared_pair_once() {
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut width = KernelTerm::int32_literal(3);
        for _ in 0..depth {
            width = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [width.clone(), width],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            Comparison::default().machine_operands(
                Operand::Shared(&width),
                Operand::Shared(&width),
                true,
            )
        });
        assert!(equal);
        assert!(work >= depth && work <= 8 * depth + 32, "{depth}: {work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
