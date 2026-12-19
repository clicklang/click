use super::*;
use crate::instrumentation::measure_deterministic_work as measure;

fn linear(samples: &[usize]) {
    for pair in samples.windows(2) {
        assert!(pair[0] > 0 && pair[1] <= 5 * pair[0] + 32, "{samples:?}");
    }
}

#[test]
fn guarded_closing_charges_each_declaration_and_guard_once() {
    let mut samples = vec![];
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let arg = |id| KernelTerm::variable(KernelType::Integer, Variable(3000 + id));
        let binders: Vec<_> = (0..depth)
            .map(|n| {
                (
                    BinderName::default(),
                    Variable(3000 + n),
                    Sort::Integer,
                    predicate(vec![arg(n), arg(0)]),
                )
            })
            .collect();
        let body = predicate(vec![arg(depth - 1), arg(0)]);
        let (closed, work) =
            measure(|| quantifiers::close_guarded_foralls(&binders, &body).unwrap());
        assert_eq!(quantifiers::quantifier_height_over(&closed), depth);
        samples.push(work);
    }
    linear(&samples);
}

#[test]
fn a_logical_diamond_stays_shared_during_keying_and_replacement() {
    use super::super::fact_keys::proposition_identity_key;
    let (mut keys, mut replacements) = (vec![], vec![]);
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let shared = |v| {
            let mut root = KernelTerm::variable(KernelType::Bool, v);
            for _ in 0..depth {
                root = KernelTerm::boolean_equal_raw([root.clone(), root]);
            }
            root
        };
        let x = Variable(9102);
        let before = shared(x);
        let goal = predicate(vec![before.clone(), before.clone()]);
        let to = KernelTerm::variable(KernelType::Bool, Variable(9103));
        let exports = crate::omt_census::conversion_count();
        let (key, cost) = measure(|| proposition_identity_key(&goal).unwrap());
        assert_eq!(key, proposition_identity_key(&goal).unwrap());
        keys.push(cost);
        let (after, cost) = measure(|| {
            before
                .transform(|term, _| {
                    Ok(
                        matches!(term.node(), KernelTermNode::Variable(v) if *v == x)
                            .then(|| to.clone()),
                    )
                })
                .unwrap()
        });
        replacements.push(cost);
        assert_eq!(after, shared(Variable(9103)));
        assert_eq!(crate::omt_census::conversion_count(), exports);
    }
    linear(&keys);
    linear(&replacements);
}

#[test]
fn nested_integer_calls_share_arguments_across_arithmetic_and_scope_edges() {
    use super::super::fact_keys::proposition_identity_key;
    let mut work = vec![];
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let variable = KernelTerm::variable(KernelType::Integer, Variable(420));
        let mut shared = variable.clone();
        for _ in 0..depth {
            let sum = KernelTerm::integer_operation(
                KernelIntegerOperator::Add,
                vec![shared.clone(), variable.clone()],
            )
            .unwrap();
            shared =
                KernelTerm::fixture_call(KernelType::Integer, "combine".into(), vec![sum, shared]);
        }
        let fold = KernelFold::new(
            KernelFoldIndex::Integer,
            Variable(420),
            Variable(421),
            [
                KernelTerm::integer_literal(0.into()),
                KernelTerm::integer_literal(8.into()),
                shared.clone(),
                shared.clone(),
            ],
        )
        .unwrap()
        .into_term();
        let goal = predicate(vec![fold, shared]);
        let start = crate::omt_census::conversion_count();
        let (key, cost) = measure(|| proposition_identity_key(&goal).unwrap());
        assert_eq!(key, proposition_identity_key(&goal).unwrap());
        assert_eq!(crate::omt_census::conversion_count(), start);
        work.push(cost);
    }
    linear(&work);
}

#[test]
fn alternating_machine_and_integer_arguments_share_the_typed_dag() {
    use super::super::fact_keys::proposition_identity_key;
    let mut samples = vec![];
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let mut shared = KernelTerm::variable(KernelType::Integer, Variable(420));
        for _ in 0..depth {
            let word = KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                "machine".into(),
                vec![shared.clone(), shared],
            );
            shared = KernelTerm::fixture_call(KernelType::Integer, "math".into(), vec![word]);
        }
        let goal = predicate(vec![shared]);
        let start = crate::omt_census::conversion_count();
        let (key, cost) = measure(|| proposition_identity_key(&goal).unwrap());
        assert_eq!(key, proposition_identity_key(&goal).unwrap());
        assert_eq!(crate::omt_census::conversion_count(), start);
        samples.push(cost);
    }
    linear(&samples);
}

#[test]
fn a_boolean_call_and_its_guarded_argument_share_one_storage_walk() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let mut root = KernelTerm::variable(KernelType::Bool, Variable(800 + depth));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(799));
        for _ in 0..depth {
            let argument = KernelTerm::boolean_if_raw([guard.clone(), root.clone(), root]);
            root = KernelTerm::fixture_call(KernelType::Bool, "guarded".into(), vec![argument]);
        }
        let before = crate::omt_census::conversion_count();
        let (key, work) = measure(|| root.condition_storage_key());
        assert_eq!(key, root.condition_storage_key());
        assert_eq!(before, crate::omt_census::conversion_count());
        samples.push(work);
    }
    linear(&samples);
}
