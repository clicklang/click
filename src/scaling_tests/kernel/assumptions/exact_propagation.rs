#[test]
fn exact_propagation_queries_and_updates_ignore_unrelated_rules() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut root = PureFactContext::new();
        for i in 0..size {
            root = root.assume_proposition(implies(atom(&format!("u{i}")), atom(&format!("v{i}"))));
        }
        root = root.assume_proposition(implies(atom("trigger"), atom("result")));
        let ((child, update), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                root.clone().assume_proposition(atom("trigger"))
            })
        });
        let (_, query) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..8 {
                assert!(child.contains_known(&atom("result")));
                assert!(!root.contains_known(&atom("result")));
                assert!(!child.contains_known(&atom("absent")));
            }
        });
        samples.push((size, update, persistent, query));
    }
    eprintln!("exact propagation unrelated rules: {samples:?}");
    assert!(
        samples
            .iter()
            .all(|s| s.1 == samples[0].1 && s.3 == samples[0].3)
    );
    assert!(samples.iter().all(|s| s.2 <= samples[0].2 * 5));
}

#[test]
fn exact_propagation_chain_and_fanout_work_follows_produced_facts() {
    for fanout in [false, true] {
        let mut samples = Vec::new();
        for size in [4, 16, 64, 256] {
            let mut root = PureFactContext::new();
            for i in 0..size {
                root = root.assume_proposition(implies(
                    atom(&format!("p{}", if fanout { 0 } else { i })),
                    atom(&format!("p{}", i + 1)),
                ));
            }
            let ((child, work), persistent) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    root.clone().assume_proposition(atom("p0"))
                })
            });
            assert!(child.contains_known(&atom(&format!("p{size}"))));
            assert!(!root.contains_known(&atom(&format!("p{size}"))));
            samples.push((size, work, persistent));
        }
        eprintln!("exact propagation fanout={fanout}: {samples:?}");
        assert!(samples.iter().all(|s| s.1 <= samples[0].1 * s.0 / 4 * 2));
        assert!(samples.iter().all(|s| s.2 <= samples[0].2 * s.0 / 4 * 5));
    }
}

#[test]
fn exact_propagation_blocked_clauses_consume_each_occurrence_once() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut root = PureFactContext::new();
        for i in 0..size {
            root = root.assume_proposition(implies(
                and(atom("trigger"), atom(&format!("guard{i}"))),
                atom(&format!("result{i}")),
            ));
        }
        let (child, work) = crate::instrumentation::measure_deterministic_work(|| {
            root.assume_proposition(atom("trigger"))
        });
        assert!(!child.contains_known(&atom("result0")));
        let (_, repeat) = crate::instrumentation::measure_deterministic_work(|| {
            child.clone().assume_proposition(atom("trigger"))
        });
        samples.push((size, work, repeat));
    }
    eprintln!("exact propagation blocked clauses: {samples:?}");
    assert!(samples.iter().all(|s| s.1 <= samples[0].1 * s.0 / 4 * 2));
    assert!(samples.iter().all(|s| s.2 == samples[0].2));
}

#[test]
fn negated_choices_publish_the_selected_truth_without_visiting_unrelated_rules() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::{KernelTerm, KernelType, StoredConditionTerm, VerificationSession};
    let _session = VerificationSession::enter();
    let [guard, yes, no] = ["guard", "yes", "no"]
        .map(|name| KernelTerm::fixture_call(KernelType::Bool, name.into(), vec![]));
    let negate = |term: &KernelTerm| {
        KernelTerm::boolean_if([
            term.clone(),
            KernelTerm::boolean_literal(false),
            KernelTerm::boolean_literal(true),
        ])
    };
    let choice = KernelTerm::boolean_if([negate(&guard), negate(&yes), negate(&no)]);
    let fact = |term: &KernelTerm, value| {
        Proposition::condition_is(StoredConditionTerm::from_root(term.clone()).unwrap(), value)
    };
    let mut baseline = None;
    for size in [4, 16, 64, 256] {
        let mut index = Index::default();
        for i in 0..size {
            assert!(
                index
                    .admit(&implies(atom(&format!("u{i}")), atom(&format!("v{i}"))))
                    .is_empty()
            );
        }
        for value in [false, true] {
            for selected in [false, true] {
                let result = fact(&choice, value);
                let test = fact(&guard, !selected);
                let expected = fact(if selected { &yes } else { &no }, !value);
                for (first, second) in [(&result, &test), (&test, &result)] {
                    let mut branch = index.clone();
                    let (derived, work) = measure_deterministic_work(|| {
                        assert!(branch.admit(first).is_empty());
                        branch.admit(second)
                    });
                    assert_eq!(derived.as_slice(), std::slice::from_ref(&expected));
                    assert!(work <= baseline.get_or_insert(work).saturating_mul(2) + 16);
                }
            }
        }
    }
}

#[test]
fn exact_integer_opposites_ignore_unrelated_rules() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::{IntegerTerm, Variable};

    let _session = crate::kernel::VerificationSession::enter();
    let x: SharedIntegerTerm = IntegerTerm::Variable(Variable(871_001)).into();
    let y: SharedIntegerTerm = IntegerTerm::Variable(Variable(871_002)).into();
    let [x_le_y, y_lt_x, x_eq_y, y_ne_x] = [
        crate::kernel::IntegerComparisonOperator::LessEqual.written(x.clone(), y.clone()),
        crate::kernel::IntegerComparisonOperator::LessThan.written(y.clone(), x.clone()),
        crate::kernel::IntegerComparisonOperator::Equal.written(x.clone(), y.clone()),
        crate::kernel::IntegerComparisonOperator::NotEqual.written(y, x),
    ]
    .map(|condition| Proposition::condition_is(condition, true));

    let mut baseline = [None, None];
    for size in [4, 16, 64, 256] {
        let mut index = Index::default();
        for i in 0..size {
            index.admit(&implies(atom(&format!("u{i}")), atom(&format!("v{i}"))));
        }
        for ((left, right), baseline) in [(&x_le_y, &y_lt_x), (&x_eq_y, &y_ne_x)]
            .into_iter()
            .zip(&mut baseline)
        {
            let mut branch = index.clone();
            assert!(!branch.admit(left).contains(&falsehood()));
            let (derived, work) = measure_deterministic_work(|| branch.admit(right));
            assert!(derived.contains(&falsehood()));
            assert!(
                work <= baseline.get_or_insert(work).saturating_mul(2) + 16,
                "rule count {size}: update cost {work}"
            );
            assert!(!index.clone().admit(right).contains(&falsehood()));
        }
    }
}
