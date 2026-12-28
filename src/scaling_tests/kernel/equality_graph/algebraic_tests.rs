// Scaling tests of `src/kernel/equality_graph/algebraic_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{click_call, int32_literal, int32_var, root_condition};

#[test]
fn a_parameter_read_uses_the_last_change_to_its_whole_object() {
    use crate::kernel::primitives::AlgebraicOperand;
    use crate::kernel::test_terms::int32_literal_value;
    use crate::kernel::{ABSTRACT_VALUE_WIDTH, ExecutionState, ProgramPoint, SymbolicMemory};

    let _session = crate::kernel::VerificationSession::enter();
    let ty = AlgebraicType::parameter("Payload".into());
    let value = variable(&ty, 77);
    let cell = Address::new("local:payload".into(), AddressOffset::constant(0));
    let other = Address::new("local:other".into(), AddressOffset::constant(0));
    let read = |point: ProgramPoint| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::MemoryLoad {
            point: point.for_exact_read(),
            pointer: Box::new(cell.clone()),
        },
    };
    let start = ExecutionState::new().with_memory(
        SymbolicMemory::new()
            .with_block("local:payload", ABSTRACT_VALUE_WIDTH + 4)
            .with_block("local:other", 4),
    );
    let before = read(start.program_point());
    let costs = [1, 16, 64, 256].map(|stores| {
        let mut state = start.clone();
        for index in 0..stores {
            let memory = state
                .memory()
                .clone()
                .store(other.clone(), int32_literal_value(index));
            state = state.with_memory(memory);
        }
        let exact = read(state.program_point());
        assert_ne!(exact, before);
        let root = crate::kernel::KernelTermImport::default().algebraic(&exact);
        let mut graph = EqualityGraph::default();
        graph.add_algebraic_equality(&before, &value);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(graph.are_algebraic_equal(AlgebraicOperand::Root(&root), &value));
            assert!(graph.are_algebraic_equal(&exact, &value));
        });

        // Even a write past the model width can touch a T. Neither the
        // changed point nor an uncertified view can borrow the old read.
        let changed = state.memory().clone().store(
            cell.offset_by_bytes(ABSTRACT_VALUE_WIDTH),
            int32_literal_value(1),
        );
        let written = state.clone().with_memory(changed);
        assert!(!graph.are_algebraic_equal(&read(written.program_point()), &value));
        let rewritten = state
            .program_point()
            .with_renamed_memory(written.program_point().seen_memory());
        assert!(!graph.are_algebraic_equal(&read(rewritten), &value));
        work
    });
    assert!(costs.iter().all(|work| *work <= costs[0] + 16), "{costs:?}");
}

#[test]
fn algebraic_closure_nested_constructor_registration_scales_with_selected_model() {
    let nominal = AlgebraicValueType::application("Tree".into(), vec![]);
    let ty = model_type("Tree", nominal);
    let costs = [4, 8, 16, 32].map(|depth| {
        let mut a = variable(&ty, 40);
        let mut b = variable(&ty, 41);
        for _ in 0..depth {
            a = constructor(&ty, "Node", vec![AlgebraicValue::Algebraic(a)]);
            b = constructor(&ty, "Node", vec![AlgebraicValue::Algebraic(b)]);
        }
        let mut graph = EqualityGraph::default();
        let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(!graph.are_algebraic_equal(&a, &b));
                graph.add_algebraic_equality(&variable(&ty, 40), &variable(&ty, 41));
                assert!(graph.are_algebraic_equal(&a, &b));
            })
        });
        (work, maps)
    });
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 3, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 3, "{costs:?}");
    }
}

#[test]
fn algebraic_disequality_lookup_through_an_alias_skips_unrelated_and_aliased_facts() {
    // `a != b` is filed in the truth index; `c == a` reaches it through the
    // shared graph, in either orientation. Neither unrelated disequalities
    // nor a longer alias chain to `c` is walked.
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let not = |a: &AlgebraicTerm, b: &AlgebraicTerm| Proposition::Not(Box::new(eq(a, b)));
    for related in [false, true] {
        let costs = [8, 32, 128, 512].map(|size| {
            let (a, b) = (variable(&ty, 60_000), variable(&ty, 60_001));
            let mut context = PureFactContext::new().assume_proposition(not(&a, &b));
            let mut alias = a.clone();
            for id in 0..size {
                if related {
                    let next = variable(&ty, 70_000 + id);
                    context = context.assume_proposition(eq(&alias, &next));
                    alias = next;
                } else {
                    context = context.assume_proposition(not(
                        &variable(&ty, 80_000 + 2 * id),
                        &variable(&ty, 80_001 + 2 * id),
                    ));
                }
            }
            let c = variable(&ty, 90_000);
            context = context.assume_proposition(eq(&c, &alias));
            let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    assert!(context.contains_known(&not(&c, &b)));
                    assert!(context.contains_known(&not(&b, &c)));
                })
            });
            (work, maps)
        });
        for pair in costs.windows(2) {
            assert!(pair[1].0 <= pair[0].0 * 2, "related={related}: {costs:?}");
            assert!(pair[1].1 <= pair[0].1 * 2, "related={related}: {costs:?}");
        }
    }
}

#[test]
fn algebraic_closure_lookup_does_not_scan_unrelated_models() {
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let costs = [8, 32, 128, 512].map(|size| {
        let mut context = PureFactContext::new();
        for id in 0..size {
            context = context.assume_proposition(eq(
                &variable(&ty, 100 + id),
                &constructor(&ty, "Node", vec![scalar(10000 + id)]),
            ));
        }
        context = context.assume_proposition(eq(&variable(&ty, 100), &variable(&ty, 50000)));
        let goal = eq(
            &variable(&ty, 50000),
            &constructor(&ty, "Node", vec![scalar(10000)]),
        );
        let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(context.contains_known(&goal));
            })
        });
        (work, maps)
    });
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn scalar_conflict_queries_and_selected_merges_skip_ambient_facts() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type(
        "ConflictScale",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let (a, b) = (variable(&ty, 80), variable(&ty, 81));
    let getter = |model| {
        click_call(
            "pending",
            vec![PureFunctionArgument::algebraic(model)],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let mut costs = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut base = PureFactContext::new();
        for index in 0..size {
            base = base.assume_condition_field(
                root_condition::int32_equal(int32_var(Variable(1000 + index)), int32_literal(7)),
                true,
            );
        }
        base = base
            .assume_condition_field(
                root_condition::int32_equal(getter(a.clone()), int32_literal(1)),
                true,
            )
            .assume_condition_field(
                root_condition::int32_equal(getter(b.clone()), int32_literal(0)),
                true,
            );
        let (child, work) = crate::instrumentation::measure_deterministic_work(|| {
            base.assume_proposition(eq(&a, &b))
        });
        assert!(child.equality_graph.has_scalar_constant_conflict());
        let (_, query_work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..64 {
                assert!(child.is_inconsistent());
            }
        });
        assert_eq!(
            query_work, 64,
            "conflict checks read one flag, regardless of ambient state"
        );
        costs.push(work);
    }
    assert!(
        costs.iter().all(|work| *work <= costs[0] * 2),
        "selected-merge work: {costs:?}"
    );
}

#[test]
fn constructor_lookup_skips_unrelated_model_classes() {
    let ty = model_type(
        "ConstructorLookupScale",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let costs = [4, 16, 64, 256].map(|size| {
        let mut context = PureFactContext::new();
        for id in 0..size {
            context = context.assume_proposition(eq(
                &variable(&ty, 1000 + id),
                &constructor(&ty, "Node", vec![scalar(id)]),
            ));
        }
        let (a, b, c) = (variable(&ty, 10), variable(&ty, 11), variable(&ty, 12));
        let ctor = constructor(&ty, "Node", vec![scalar(7)]);
        context = context
            .assume_proposition(eq(&a, &b))
            .assume_proposition(eq(&b, &c))
            .assume_proposition(eq(&c, &ctor));
        // A root witness builds its written form once, on its first query;
        // measure the lookup itself, after that one-time conversion.
        assert_eq!(context.known_algebraic_constructor(&a), Some(ctor.clone()));
        let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(context.known_algebraic_constructor(&a), Some(ctor));
            })
        });
        (work, maps)
    });
    for pair in costs.windows(2) {
        assert_eq!(pair[1].0, pair[0].0, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
fn constructor_class_joins_skip_ambient_constructor_classes() {
    let ty = model_type(
        "InjectiveScale",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let costs = [16, 64, 256, 1024].map(|size| {
        let mut graph = EqualityGraph::default();
        for id in 0..size {
            graph.add_algebraic_equality(
                &variable(&ty, 100 + id),
                &constructor(&ty, "Node", vec![scalar(10000 + id)]),
            );
        }
        let (((), work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                graph.add_algebraic_equality(&variable(&ty, 100), &variable(&ty, 101));
                assert!(
                    graph
                        .are_int32_equal(&int32_var(Variable(10000)), &int32_var(Variable(10001)),)
                );
            })
        });
        (work, maps)
    });
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
fn constructor_class_chains_join_fields_in_linear_work() {
    let ty = model_type(
        "InjectiveChain",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let costs = [16, 64, 256, 1024].map(|size| {
        let mut graph = EqualityGraph::default();
        for id in 0..size {
            graph.add_algebraic_equality(
                &variable(&ty, 100 + id),
                &constructor(&ty, "Node", vec![scalar(10000 + id)]),
            );
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for id in 1..size {
                graph
                    .add_algebraic_equality(&variable(&ty, 100 + id - 1), &variable(&ty, 100 + id));
            }
        });
        assert!(graph.are_int32_equal(
            &int32_var(Variable(10000)),
            &int32_var(Variable(10000 + size - 1)),
        ));
        work
    });
    for pair in costs.windows(2) {
        assert!(pair[1] <= pair[0] * 6, "{costs:?}");
    }
}
