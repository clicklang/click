// Scaling tests of `src/kernel/termination.rs` (module `termination_scaling_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// The deepest graph: height equals the node count, so every level holds
/// one function and the check settles `n` levels in ascending order.
#[test]
fn one_long_call_chain_costs_linear_termination_work() {
    let name = |index: usize| format!("chain{index:06}");
    let mut samples = Vec::new();
    for size in SIZES {
        let rules = (0..size)
            .map(|index| {
                let callees = if index + 1 < size {
                    vec![name(index + 1)]
                } else {
                    Vec::new()
                };
                rule(&name(index), &callees)
            })
            .collect::<Vec<_>>();
        samples.push(sample(size, &rules, |heights, verdicts| {
            assert_eq!(heights[&name(0)], size - 1);
            assert_eq!(heights[&name(size - 1)], 0);
            assert_eq!(verdicts.rules.len(), size, "a call chain all terminates");
            assert!(verdicts.refusals.is_empty());
        }));
    }
    report("call chain", &samples);
    assert_near_linear("call chain", &samples);
}

/// The widest graph: one level of `n` leaves, and a root whose own call
/// list is the whole edge set.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn wide_fan_out_costs_linear_termination_work() {
    let leaf = |index: usize| format!("leaf{index:06}");
    let mut samples = Vec::new();
    for size in SIZES {
        let leaves = (0..size).map(leaf).collect::<Vec<_>>();
        let mut rules = vec![rule("root", &leaves)];
        rules.extend(leaves.iter().map(|name| rule(name, &[])));
        samples.push(sample(size, &rules, |heights, verdicts| {
            assert_eq!(heights["root"], 1);
            assert_eq!(heights[&leaf(0)], 0);
            assert_eq!(
                verdicts.rules.len(),
                size + 1,
                "a root over terminating leaves terminates"
            );
            assert!(verdicts.refusals.is_empty());
        }));
    }
    report("wide fan-out", &samples);
    assert_near_linear("wide fan-out", &samples);
}

/// Many two-member cycles, each with its own caller. Every cycle member is
/// refused for unmeasured recursion, every refusal is pushed through the
/// level worklist, and every caller then reads a refused callee.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn many_small_unmeasured_cycles_cost_linear_termination_work() {
    let ping = |index: usize| format!("ping{index:06}");
    let pong = |index: usize| format!("pong{index:06}");
    let caller = |index: usize| format!("caller{index:06}");
    let mut samples = Vec::new();
    for size in SIZES {
        let groups = size / 2;
        let mut rules = Vec::new();
        for index in 0..groups {
            rules.push(rule(&ping(index), &[pong(index)]));
            rules.push(rule(&pong(index), &[ping(index)]));
            rules.push(rule(&caller(index), &[ping(index)]));
        }
        samples.push(sample(size, &rules, |heights, verdicts| {
            assert_eq!(heights[&ping(0)], 0, "a cycle's members share a height");
            assert_eq!(heights[&pong(0)], 0);
            assert_eq!(heights[&caller(0)], 1);
            assert!(verdicts.rules.is_empty(), "nothing here terminates");
            for index in [0, groups - 1] {
                assert!(matches!(
                    verdicts.refusals[&ping(index)],
                    TerminationRefusal::UnmeasuredRecursion { .. }
                ));
                assert!(matches!(
                    verdicts.refusals[&pong(index)],
                    TerminationRefusal::UnmeasuredRecursion { .. }
                ));
                assert_eq!(
                    verdicts.refusals[&caller(index)],
                    TerminationRefusal::Callee {
                        callee: ping(index)
                    }
                );
            }
        }));
    }
    report("many small unmeasured cycles", &samples);
    assert_near_linear("many small unmeasured cycles", &samples);
}

/// One strongly connected component of `n` functions: the planner's
/// explicit stack holds every member at once, and the check settles them
/// as a single level.
#[test]
fn one_large_cycle_costs_linear_termination_work() {
    let name = |index: usize| format!("ring{index:06}");
    let mut samples = Vec::new();
    for size in SIZES {
        let rules = (0..size)
            .map(|index| rule(&name(index), &[name((index + 1) % size)]))
            .collect::<Vec<_>>();
        samples.push(sample(size, &rules, |heights, verdicts| {
            assert!(
                (0..size).all(|index| heights[&name(index)] == 0),
                "one cycle is one level"
            );
            assert!(verdicts.rules.is_empty());
            assert!(
                (0..size).all(|index| matches!(
                    verdicts.refusals[&name(index)],
                    TerminationRefusal::UnmeasuredRecursion { .. }
                )),
                "every member of an unmeasured cycle is refused for it"
            );
        }));
    }
    report("one large cycle", &samples);
    assert_near_linear("one large cycle", &samples);
}

/// A layered DAG whose edges outnumber its nodes four to one, so a check
/// linear in edges and one linear only in nodes are distinguishable.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn a_layered_dag_costs_linear_termination_work() {
    const WIDTH: usize = 8;
    const FAN_OUT: usize = 4;
    let name = |layer: usize, index: usize| format!("dag{layer:06}_{index}");
    let mut samples = Vec::new();
    for size in SIZES {
        let layers = size.div_ceil(WIDTH);
        let nodes = layers * WIDTH;
        let mut rules = Vec::new();
        for layer in 0..layers {
            for index in 0..WIDTH {
                let callees = if layer + 1 < layers {
                    (0..FAN_OUT)
                        .map(|step| name(layer + 1, (index + step) % WIDTH))
                        .collect::<Vec<_>>()
                } else {
                    Vec::new()
                };
                rules.push(rule(&name(layer, index), &callees));
            }
        }
        assert_eq!(rules.len(), nodes);
        samples.push(sample(size, &rules, |heights, verdicts| {
            assert_eq!(heights[&name(0, 0)], layers - 1, "the top layer is deepest");
            assert_eq!(heights[&name(layers - 1, 0)], 0);
            assert_eq!(verdicts.rules.len(), nodes, "a DAG all terminates");
            assert!(verdicts.refusals.is_empty());
        }));
    }
    report("layered DAG", &samples);
    assert_near_linear("layered DAG", &samples);
}

/// One function of `n` sequential ranked loops, each with its certified
/// rule. Binding every rule to its source loop and checking every measure's
/// address escape read the function once, not once per loop: the loop
/// lookup and the address-taken walk were each a whole-function walk per
/// loop, so the check was quadratic in the loops of one function
/// (see "Sequential loop clauses" in
/// `docs/internals/verification-efficiency.md`).
#[test]
fn many_ranked_loops_in_one_function_cost_linear_termination_work() {
    let ranked_loop = || {
        let i = ProgramExpression::Variable(("i".to_string()).into());
        ProgramStatement::Loop {
            test: crate::kernel::LoopTestRegion::expression(
                ProgramExpression::LessThan(
                    Box::new(i.clone()),
                    Box::new(crate::kernel::program_expression::int32_literal(4)),
                ),
                crate::kernel::LoopTestPosition::BeforeBody,
            ),
            update: None,
            invariant: Vec::new(),
            representation_invariant: None,
            invariant_checks: Vec::new(),
            effect_checks: Vec::new(),
            resource_specs: Vec::new(),
            ranking_measures: vec![RankingComponent::ProgramExpression(
                ProgramExpression::Subtract(
                    Box::new(crate::kernel::program_expression::int32_literal(4)),
                    Box::new(i),
                ),
            )],
            structural_measure: None,
            backedge_target: None,
            natural_exit_target: None,
            body: Box::new(ProgramStatement::Skip),
        }
    };
    // Balanced, as `calls_body` builds its calls, so the walks measure work
    // rather than the host's stack.
    fn sequence(statements: &[ProgramStatement]) -> ProgramStatement {
        match statements {
            [] => ProgramStatement::Skip,
            [only] => only.clone(),
            _ => {
                let (left, right) = statements.split_at(statements.len() / 2);
                ProgramStatement::seq(Arc::new(sequence(left)), Arc::new(sequence(right)))
            }
        }
    }
    let mut samples = Vec::new();
    for size in SIZES {
        let loops = (0..size).map(|_| ranked_loop()).collect::<Vec<_>>();
        let function =
            ProgramFunction::new(ProgramType::Void, "loops", Vec::new(), sequence(&loops));
        let loop_rules = BTreeMap::from([(
            "loops".to_string(),
            (0..size)
                .map(|index| VerifiedLoopRule {
                    symbolic_entry_state: ExecutionState::default(),
                    loop_statement: ranked_loop(),
                    loop_evidence: function
                        .open_loop_proof(index, ranked_loop())
                        .unwrap()
                        .loop_evidence,
                    required_assumptions: PureFactContext::new(),
                    paths: Vec::new(),
                    composite_resource_definitions: Vec::new(),
                    recursion_anchor: None,
                    variable_index: Default::default(),
                })
                .collect::<Vec<_>>(),
        )]);
        let rules = [VerifiedFunctionRule {
            pointer_result: None,
            function,
            descent_completion: None,
            concrete_loop_exits: None,
            loop_semantics: LoopSemantics::ApplyVerifiedRules,
            checked_callees: None,
            applied_tactics: Default::default(),
        }];
        let heights = program_termination_height_plan(&rules, &[]);
        let (verdicts, check_work) = crate::instrumentation::measure_deterministic_work(|| {
            program_verified_function_termination_rules(
                &rules,
                &[],
                &loop_rules,
                &[],
                &heights,
                &BTreeSet::new(),
                &BTreeSet::new(),
                &BTreeSet::new(),
            )
            .expect("certified ranked loops check")
        });
        assert!(
            verdicts.refusals.is_empty() && verdicts.rules.len() == 1,
            "every loop is ranked: {verdicts:?}"
        );
        samples.push(Sample {
            size,
            nodes: size,
            plan_work: 1,
            check_work,
        });
    }
    report("ranked loops", &samples);
    assert_near_linear("ranked loops", &samples);
}

/// One interface with `n` implementations and `n` callers, once with every
/// implementation returning and once with one that calls back through it.
/// The interface is one node, so callers and implementations add up rather
/// than multiply. The same holds of the functions a pointer call may run:
/// every implementation makes one, and every caller's address is taken.
#[test]
fn recursive_dispatch_costs_linear_termination_work() {
    let name = |kind: &str, index: usize| format!("{kind}{index:06}");
    let named = CallDependency::from("interface");
    let virtual_method = CallDependency::CppVirtual("interface".to_string());
    for (interface, recursive, through_pointers) in [
        (&named, false, false),
        (&named, true, false),
        (&named, false, true),
        (&named, true, true),
        (&virtual_method, false, false),
        (&virtual_method, true, false),
    ] {
        let mut samples = Vec::new();
        for size in SIZES {
            let mut calls = BTreeMap::new();
            let mut addressed = Vec::new();
            for index in 0..size {
                calls.insert(name("caller", index), BTreeSet::from([interface.clone()]));
                let mut called = BTreeSet::new();
                if through_pointers {
                    called.insert("callback#indirect".into());
                    addressed.push(name(if recursive { "caller" } else { "body" }, index));
                }
                calls.insert(name("body", index), called);
            }
            if recursive && !through_pointers {
                calls.insert(
                    name("body", size - 1),
                    BTreeSet::from([name("caller", 0).into()]),
                );
            }
            let bodies = (0..size).map(|index| name("body", index)).collect();
            let dispatch = TerminationDispatch::from([("interface".to_string(), bodies)]);
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                recursive_dispatch(&calls, &dispatch, addressed.iter())
            });
            assert_eq!(found.contains("interface"), recursive);
            samples.push(Sample {
                size,
                nodes: calls.len() + 1,
                plan_work: work,
                check_work: 0,
            });
        }
        report("recursive dispatch", &samples);
        assert_near_linear("recursive dispatch", &samples);
    }
}
