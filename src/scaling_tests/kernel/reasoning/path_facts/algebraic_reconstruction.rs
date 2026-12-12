use super::*;

#[test]
fn identity_match_check_scales_with_its_constructor_fields() {
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let bindings = (0..size)
            .map(|i| {
                let variable = Variable(992_000 + i as u64);
                match i % 3 {
                    0 => AlgebraicValue::Integer(IntegerTerm::var(variable)),
                    1 => AlgebraicValue::Program(
                        crate::kernel::MachineIntegerType::Int128.symbolic_value(variable),
                    ),
                    _ => AlgebraicValue::Program(
                        crate::kernel::MachineIntegerType::UInt128.symbolic_value(variable),
                    ),
                }
            })
            .collect::<Vec<_>>();
        let value =
            KernelMatch::test_scrutinee(bindings.iter().map(AlgebraicValue::value_type).collect());
        let mut matched = value.clone();
        matched.node = AlgebraicTermNode::Match {
            scrutinee: Box::new(value.clone()),
            arms: vec![AlgebraicResultMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                body: AlgebraicTerm {
                    algebraic_type: value.algebraic_type.clone(),
                    node: AlgebraicTermNode::Constructor {
                        variant: "Arm".into(),
                        fields: bindings.clone(),
                    },
                },
                bindings,
            }],
        };
        let goal = Proposition::Equal(
            Term::Algebraic(value.into()),
            Term::Algebraic(matched.into()),
        );
        let checkers = [
            solve_builtin_prop,
            crate::kernel::proof::fact_reasoning::computes_leaf,
        ];
        for check in checkers {
            let (holds, work) = crate::instrumentation::measure_deterministic_work(|| check(&goal));
            assert!(holds);
            assert!(
                (size..=4 * size + 32).contains(&work),
                "size={size} work={work}"
            );
        }
    }
}
