// Scaling tests of `src/kernel/reasoning/path_facts.rs` (module
// `native_observation_guard_tests`): exact native observation guard queries.
use super::*;

#[test]
fn native_observation_guard_work_is_flat_beside_unrelated_ambient_conditions() {
    for ty in crate::kernel::machine_integer::FORMATS_32_64 {
        let mut samples = Vec::new();
        for size in [16, 64, 256, 1024] {
            let _session = crate::kernel::VerificationSession::enter();
            let (native, observed) = equalities(ty);
            let mut context = PureFactContext::new().defer_non_exact_condition_reasoning();
            for index in 0..size {
                context = context.assume_proposition(crate::kernel::Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::variable(Variable(913_000 + index)),
                    true,
                ));
            }
            context = context.assume_condition_field(native, false);
            let no_path_facts = ExecutionFacts::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                decide_stored_with_facts(&context, &no_path_facts, &observed)
            });
            assert_eq!(result, Some(false));
            assert!(work < 512, "{ty:?}, {size}: {work}");
            samples.push(work);
        }
        assert!(
            samples.iter().max().unwrap() - samples.iter().min().unwrap() <= 64,
            "{ty:?}: {samples:?}"
        );
    }
}

fn growing_arithmetic_guards(truth: Option<bool>) {
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
    };
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let variable =
            |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let mut root = variable(985001);
        let other = variable(985002);
        let zero = crate::kernel::test_terms::machine_literal(ty, 0);
        let observe =
            |root| IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap());
        let mut context = PureFactContext::new().defer_non_exact_condition_reasoning();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for n in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root, zero.clone()],
                );
                context = context.assume_proposition(crate::kernel::Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::variable(Variable(985010 + n)),
                    true,
                ));
                let goal = crate::kernel::IntegerComparisonOperator::Equal
                    .condition(observe(root.clone()), observe(other.clone()));
                let path = truth.map_or_else(ExecutionFacts::new, |truth| {
                    ExecutionFacts::from(vec![ExecutionPureFact::new(Proposition::condition_is(
                        goal.clone(),
                        truth,
                    ))])
                });
                assert_eq!(decide_stored_with_facts(&context, &path, &goal), truth);
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{truth:?}: {samples:?}"
    );
}

#[test]
fn growing_proven_execution_guards_reuse_prefixes() {
    growing_arithmetic_guards(Some(true));
}
#[test]
fn growing_refuted_execution_guards_reuse_prefixes() {
    growing_arithmetic_guards(Some(false));
}
#[test]
fn growing_unresolved_execution_guards_reuse_prefixes() {
    growing_arithmetic_guards(None);
}

#[test]
fn selected_obligation_lookup_ignores_unrelated_facts() {
    use crate::kernel::KernelTermExport;
    let samples = [16, 64, 256, 1024].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (native, observed) = equalities(MachineIntegerType::Int32);
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(crate::kernel::Proposition::condition_is(
                crate::kernel::StoredConditionTerm::variable(Variable(914_000 + index)),
                true,
            ));
        }
        let context = context.assume_condition_field(native, false);
        let query = Proposition::condition_is(observed, false);
        let exports = KernelTermExport::machine_export_count();
        let (obligations, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut obligations = Vec::new();
            add_required_proof_obligation_without_search(
                &mut obligations,
                &context,
                query,
                None,
                None,
            );
            obligations
        });
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    });
    assert!(samples[0] > 0);
    assert!(
        samples.iter().max().unwrap() - samples.iter().min().unwrap() <= 64,
        "{samples:?}"
    );
}

/// `i * 16`, with `i == 2^59` and with no constant known for `i`, beside
/// `unrelated` other equalities and `equal` other names of `i`.
#[test]
fn an_overflow_of_known_constants_costs_the_same_beside_any_facts() {
    use crate::kernel::test_terms::{int64_literal, int64_var};
    let ty = MachineIntegerType::Int64;
    let work = |known: bool, unrelated: u64, equal: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let equals = |left: &crate::kernel::KernelTerm, right: &crate::kernel::KernelTerm| {
            crate::kernel::Proposition::condition_is(
                crate::kernel::test_terms::root_condition::written_comparison(
                    ty,
                    CompareRelation::Equal,
                    [left, right],
                ),
                true,
            )
        };
        let index = int64_var(Variable(986_001));
        let mut context = PureFactContext::new();
        if known {
            context = context.assume_proposition(equals(&index, &int64_literal(1 << 59)));
        }
        for other in 0..unrelated {
            let name = int64_var(Variable(987_000 + other));
            context = context.assume_proposition(equals(&name, &int64_literal(other as i64)));
        }
        for name in 0..equal {
            let name = int64_var(Variable(990_000 + name));
            context = context.assume_proposition(equals(&name, &index));
        }
        let sixteen = int64_literal(16);
        let operands = [&index, &sixteen].map(MachineOperandView::Shared);
        // The equalities settle into the graph once, whoever asks first.
        let _ = context.equality_graph.uint64_constant_view(operands[0]);
        let (decided, work) = crate::instrumentation::measure_deterministic_work(|| {
            known_constants_overflow(&context, ty, OverflowOperation::Multiply, operands)
        });
        assert_eq!(decided, known.then_some(true));
        work
    };
    for known in [true, false] {
        let expected = work(known, 1, 1);
        for size in [16, 64, 256] {
            for (unrelated, equal) in [(size, 1), (1, size)] {
                let work = work(known, unrelated, equal);
                assert!(
                    work <= expected + 8,
                    "{known} {unrelated} {equal}: {work}, {expected}"
                );
            }
        }
    }
}
