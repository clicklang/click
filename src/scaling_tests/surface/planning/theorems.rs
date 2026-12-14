#[test]
fn conclusion_index_ignores_unrelated_theorems_on_hits_and_misses() {
    let file = parser::parse("function selected(x: Integer) -> Integer { x } theorem law(x: Integer) { ensures selected(x) == x; } theorem probe(value: Integer) { ensures selected(value) == value; }").unwrap();
    let template = &file.theorem_definitions()[0];
    let Ensure::Proposition(goal) = file.theorem_definitions()[1].ensures()[0].ensure() else {
        panic!()
    };
    for size in [0, 64, 256, 1024] {
        let mut index = TheoremConclusionIndex::default();
        for ordinal in 0..size {
            let mut theorem = template.clone();
            theorem.name = format!("unused{ordinal}");
            let Ensure::Proposition(SyntaxProposition::Comparison {
                left: SyntaxTerm::Call { name, .. },
                ..
            }) = &mut theorem.ensures[0].ensure
            else {
                panic!()
            };
            *name = format!("unused_function{ordinal}");
            index.insert(&theorem, ordinal);
        }
        index.insert(template, size);
        for reversed in [false, true] {
            let mut goal = goal.clone();
            if reversed {
                let SyntaxProposition::Comparison { left, right, .. } = &mut goal else {
                    panic!()
                };
                std::mem::swap(left, right);
            }
            let ((count, work), lookup_work) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    index.candidates(&goal, usize::MAX).count()
                })
            });
            assert_eq!(count, 1);
            assert_eq!(work, 8);
            assert!(
                lookup_work <= 12 * (size + 2).ilog2() as usize + 16,
                "index scanned {size} unrelated theorems: {lookup_work}"
            );
            let mut missing = goal.clone();
            let SyntaxProposition::Comparison { left, right, .. } = &mut missing else {
                panic!()
            };
            match (left, right) {
                (SyntaxTerm::Call { name, .. }, _) | (_, SyntaxTerm::Call { name, .. }) => {
                    *name = "absent".into()
                }
                _ => panic!(),
            }
            let (count, work) = crate::persistent::measure_persistent_work(|| {
                index.candidates(&missing, usize::MAX).count()
            });
            assert_eq!(count, 0);
            assert!(
                work <= 12 * (size + 2).ilog2() as usize + 16,
                "miss scanned {size} unrelated theorems: {work}"
            );
        }
    }
}

#[test]
fn conclusion_index_prefix_and_related_candidate_work_are_bounded() {
    let file = parser::parse("function selected(x: Integer) -> Integer { x } theorem law(x: Integer) { ensures selected(x) == x; }").unwrap();
    let template = &file.theorem_definitions()[0];
    let Ensure::Proposition(goal) = template.ensures()[0].ensure() else {
        panic!()
    };
    for size in [8, 32, 128, 512] {
        let mut index = TheoremConclusionIndex::default();
        for ordinal in 0..size {
            index.insert(template, ordinal);
        }
        let (count, work) = crate::instrumentation::measure_deterministic_work(|| {
            index
                .candidates(goal, usize::MAX)
                .map(|candidate| {
                    assert!(
                        theorem_conclusion_matches(
                            template,
                            candidate.conclusion(template),
                            goal,
                            &[]
                        )
                        .next()
                        .is_some()
                    );
                })
                .count()
        });
        assert_eq!(count, size);
        assert!(
            work <= 8 * size + 7,
            "candidate matching was superlinear: {size}: {work}"
        );
        assert_eq!(index.candidates(goal, size / 2).count(), size / 2);
        assert_eq!(index.candidates(goal, 0).count(), 0);
    }
}

#[test]
fn symmetric_match_alternatives_stop_at_the_existing_work_budget() {
    for size in [8usize, 16, 32] {
        let parameters = (0..size)
            .map(|i| format!("x{i}: Integer, y{i}: Integer"))
            .collect::<Vec<_>>()
            .join(", ");
        let comparisons = (0..size)
            .map(|i| format!("x{i} == y{i}"))
            .collect::<Vec<_>>()
            .join(" and ");
        let source = format!("theorem law({parameters}) {{ ensures {comparisons}; }}");
        let file = parser::parse(&source).unwrap();
        let theorem = &file.theorem_definitions()[0];
        let Ensure::Proposition(goal) = theorem.ensures()[0].ensure() else {
            panic!()
        };
        crate::instrumentation::with_run_work_limit(256, || {
            let mut applications = match_theorem_conclusion(theorem, 0, goal);
            assert!(applications.by_ref().count() < 256);
            assert!(crate::instrumentation::deadline_exceeded());
            assert!(applications.next().is_none());
        });
    }
}

#[test]
fn premise_matching_stops_at_the_search_budget() {
    let file =
        parser::parse("theorem law(x: Integer, k: Integer) { requires x == k; ensures x < 7; }")
            .unwrap();
    let theorem = &file.theorem_definitions()[0];
    let Ensure::Proposition(goal) = theorem.ensures()[0].ensure() else {
        panic!()
    };
    for count in [64, 256, 1024] {
        let premises = vec![goal; count];
        crate::instrumentation::with_run_work_limit(32, || {
            let mut matches = theorem_conclusion_matches(theorem, goal, goal, &premises);
            assert!(matches!(
                matches.next(),
                Some(TheoremConclusionMatch::Exhausted)
            ));
            assert!(matches.next().is_none());
        });
    }
}

#[test]
fn conclusion_lookup_skips_unrelated_conjuncts() {
    let file = parser::parse("function selected(x: Integer) -> Integer { x } theorem law(x: Integer) { ensures selected(x) == x; }").unwrap();
    let template = &file.theorem_definitions()[0];
    let Ensure::Proposition(goal) = template.ensures()[0].ensure() else {
        panic!()
    };
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut theorem = template.clone();
        let mut body = goal.clone();
        for i in 0..size {
            let mut sibling = goal.clone();
            let SyntaxProposition::Comparison {
                left: SyntaxTerm::Call { name, .. },
                ..
            } = &mut sibling
            else {
                panic!()
            };
            *name = format!("other{i}");
            body = SyntaxProposition::And(Box::new(body), Box::new(sibling));
        }
        theorem.ensures[0].ensure = Ensure::Proposition(body);
        let mut index = TheoremConclusionIndex::default();
        index.insert(&theorem, 0);
        let (hits, work) = crate::instrumentation::measure_deterministic_work(|| {
            index
                .candidates(goal, 1)
                .filter(|candidate| {
                    matches!(
                        theorem_conclusion_matches(
                            &theorem,
                            candidate.conclusion(&theorem),
                            goal,
                            &[]
                        )
                        .next(),
                        Some(TheoremConclusionMatch::Application(_))
                    )
                })
                .count()
        });
        assert_eq!(hits, 1);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|&work| work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn competing_conclusions_with_absent_predicates_skip_application() {
    let file = parser::parse(
        "predicate missing(x: int32) { x == 0 }
         predicate present(x: int32) { x == 1 }
         theorem decoy(x: int32) { requires 0 <= x and missing(x); ensures x <= 10; }
         theorem useful(x: int32) { requires present(x); ensures x <= 10; }",
    )
    .unwrap();
    let predicates = PredicateEnvironment::new(file.predicate_definitions());
    let fact = crate::kernel::Proposition::Predicate {
        name: "present".into(),
        arguments: vec![],
    };
    let filter = PremiseFilter::new(&predicates, std::iter::once(&fact));
    let decoy = &file.theorem_definitions()[0];
    let useful = &file.theorem_definitions()[1];
    let Ensure::Proposition(goal) = useful.ensures()[0].ensure() else {
        panic!()
    };
    for size in [0, 8, 64, 256] {
        let mut index = TheoremConclusionIndex::default();
        for ordinal in 0..size {
            index.insert(decoy, ordinal);
        }
        index.insert(useful, size);
        let (remaining, work) = crate::instrumentation::measure_deterministic_work(|| {
            index
                .candidates(goal, usize::MAX)
                .filter(|candidate| {
                    let theorem = if candidate.name == "decoy" {
                        decoy
                    } else {
                        useful
                    };
                    !filter.excludes(theorem)
                })
                .count()
        });
        assert_eq!(remaining, 1);
        assert!(work <= 8 * size + 12, "{size} decoys cost {work}");
    }
}
