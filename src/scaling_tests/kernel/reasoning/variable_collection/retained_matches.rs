use super::*;
use crate::kernel::{KernelIntegerOperator, KernelMatchArm, KernelTerm, KernelTermImport};

// A pointer is present at its address, provenance and bounds owner.
// Following the same producer once per occurrence at every nesting
// level would make a chain of projections exponential.
#[test]
fn nested_pointer_matches_share_their_scope_summaries() {
    use crate::kernel::{AlgebraicValueType, ProgramType};
    let samples = [4, 16, 64].map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = ProgramType::Int32.ptr();
        let pointer = |id| {
            let crate::kernel::ProgramValue::Pointer(p) =
                ty.symbolic_binding(Variable(id)).unwrap()
            else {
                unreachable!()
            };
            KernelTerm::shared_pointer_value(p.shared().clone())
        };
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ty),
        ]));
        let mut value = pointer(999_000);
        for i in 0..depth {
            value = KernelMatch::test_arm(
                scrutinee.clone(),
                vec![pointer(998_000 + i)],
                Default::default(),
                value,
            )
            .into_program_result();
        }
        let p = value.pointer_payload().unwrap().export().unwrap();
        let ((variables, summary), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let mut variables = BTreeSet::new();
                collect_pointer_bitvector_variables(p.address(), &mut variables);
                let summary =
                    collect_pointer_scope_summary(p.address(), &mut ScopeSummaries::default());
                (variables, summary)
            });
        assert!(variables.contains(&Variable(999_000)));
        assert_eq!(summary.max, 999_000);
        work
    });
    for [prev, next] in samples.array_windows() {
        assert!(*prev > 0 && *next <= 5 * prev, "{samples:?}");
    }
}

#[test]
fn match_scope_readers_share_growing_arm_bodies() {
    for size in [8, 32, 128] {
        let mut body = KernelTerm::variable(KernelType::Integer, Variable(991910));
        for _ in 0..size {
            body =
                KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![body.clone(), body])
                    .unwrap();
        }
        let scrutinee = KernelTermImport::default().argument(&PureFunctionArgument::algebraic(
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]),
        ));
        let arms = (0..size)
            .map(|_| {
                (
                    KernelMatchArm {
                        variant: "Arm".into(),
                        binding_names: Default::default(),
                        bindings: vec![KernelTerm::variable(KernelType::Integer, Variable(991911))],
                    },
                    body.clone(),
                )
            })
            .collect();
        let matched = KernelMatch::fixture(KernelType::Integer, scrutinee, arms).unwrap();
        let (variables, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            collect_match_variables(&matched, FoldVariableRead::IntegerFree, &mut variables);
            variables
        });
        assert_eq!(variables, BTreeSet::from([Variable(991910)]));
        assert!(work <= 30 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn match_scope_readers_merge_only_changed_binding_paths() {
    for size in [8, 32, 128] {
        let mut body = KernelTerm::variable(KernelType::Integer, Variable(992000));
        for n in 1..size {
            body = KernelTerm::integer_operation(
                KernelIntegerOperator::Add,
                vec![
                    body,
                    KernelTerm::variable(KernelType::Integer, Variable(992000 + n as u64)),
                ],
            )
            .unwrap();
        }
        let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        let variants: std::sync::Arc<[crate::kernel::AlgebraicVariantType]> = (0..size)
            .map(|n| crate::kernel::AlgebraicVariantType {
                name: format!("Case{n}"),
                fields: vec![AlgebraicValueType::Integer],
            })
            .collect::<Vec<_>>()
            .into();
        let key = scrutinee.algebraic_type.value_type();
        scrutinee.algebraic_type = scrutinee
            .algebraic_type
            .with_test_variants(variants.clone());
        scrutinee.algebraic_type.schemas = crate::kernel::AlgebraicSchemas::new(
            std::collections::BTreeMap::from([(key, variants)]),
        );
        let scrutinee =
            KernelTermImport::default().argument(&PureFunctionArgument::algebraic(scrutinee));
        let arms = (0..size)
            .map(|n| {
                (
                    KernelMatchArm {
                        variant: format!("Case{n}"),
                        binding_names: Default::default(),
                        bindings: vec![KernelTerm::variable(
                            KernelType::Integer,
                            Variable(992000 + n as u64),
                        )],
                    },
                    body.clone(),
                )
            })
            .collect();
        let matched = KernelMatch::fixture(KernelType::Integer, scrutinee, arms).unwrap();
        let (variables, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut variables = BTreeSet::new();
            collect_match_variables(&matched, FoldVariableRead::IntegerFree, &mut variables);
            variables
        });
        assert_eq!(
            variables,
            (0..size).map(|n| Variable(992000 + n as u64)).collect()
        );
        assert!(work <= 30 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn freshening_conditional_arms_visits_each_shared_machine_match_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let ty = KernelType::Program(format.program_type());
    let largest = Variable(1_006_679);
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let guard = KernelTerm::variable(KernelType::Bool, Variable(1_006_677));
    for depth in [4, 8, 12] {
        let mut body = KernelTerm::variable(ty.clone(), largest);
        for _ in 0..depth {
            let arm = KernelMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![],
            };
            body = KernelMatch::fixture(
                ty.clone(),
                scrutinee.clone(),
                vec![(arm.clone(), body.clone()), (arm, body)],
            )
            .unwrap()
            .into_term();
        }
        let root = KernelTerm::machine_if_shared(
            format,
            [
                guard.clone(),
                body,
                KernelTerm::variable(ty.clone(), Variable(1_006_678)),
            ],
        );
        let (summary, work) = crate::instrumentation::measure_deterministic_work(|| {
            collect_machine_operand_scope_summary(
                MachineOperandView::Shared(&root),
                &mut Default::default(),
            )
        });
        assert_eq!(summary.max, largest.0);
        assert!(work <= 80 * depth + 100, "depth={depth}, work={work}");
    }
}
