use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::equality_graph::EqualityGraph;

fn offset(id: u64) -> AddressOffset {
    AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(id)), 4)
}

fn guard() -> StoredConditionTerm {
    StoredConditionTerm::address_offset_equal(&offset(51), &offset(52))
}

fn choice() -> OldMachineTerm {
    OldMachineTerm::If {
        condition: guard(),
        then_term: Box::new(OldMachineTerm::constant(7)),
        else_term: Box::new(OldMachineTerm::constant(0)),
    }
}

fn graph() -> EqualityGraph {
    let mut graph = EqualityGraph::default();
    graph.add_offset_equality(&offset(51).clone(), &offset(52).clone());
    graph
}

#[test]
fn cited_graph_decides_stored_pointer_equations_at_either_polarity() {
    let _session = VerificationSession::enter();
    let addresses = [99849, 99850].map(|v| Address::symbolic(Variable(v)));
    let offsets = [99851, 99852].map(offset);
    let pointers = addresses.each_ref().map(|a| {
        Pointer::new(a.clone(), ProgramType::Int32Pointer)
            .with_element_count(OldMachineTerm::uint64_constant(5))
    });
    for root in [
        KernelTerm::address_equal_raw(addresses.each_ref().map(|a| a.shared().clone())),
        KernelTerm::address_offset_equal_raw(offsets.each_ref().map(|o| o.shared().clone())),
        KernelTerm::pointer_equal_raw(pointers.each_ref().map(|p| p.shared().clone())),
    ] {
        let written = crate::kernel::StoredConditionTerm::from_root(root.clone())
            .ok_or("Boolean term")
            .unwrap();
        let mut positive = EqualityGraph::default();
        written
            .with_written_pointer_equality(|pair| match pair {
                WrittenPointerEquality::Address([a, b]) => {
                    positive.add_equality(a, b);
                }
                WrittenPointerEquality::Offset([a, b]) => {
                    positive.add_offset_equality(a, b);
                }
                WrittenPointerEquality::Pointer([a, b]) => positive.add_pointer_equality(a, b),
            })
            .unwrap();
        let empty = EqualityGraph::default();
        let mut negative = EqualityGraph::default();
        assert!(negative.add_condition(&written, false));
        let facts = HashMap::new();
        let direct = HashMap::from([(written.mirrored_pointer_equality().unwrap(), false)]);
        for truth in [true, false] {
            let goal = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                truth,
            );
            for (map, selected, ambient, decision) in [
                (&facts, &positive, &empty, Some(true)),
                (&facts, &negative, &empty, Some(false)),
                (&facts, &empty, &negative, None),
                (&direct, &positive, &empty, Some(false)),
            ] {
                let result = TermRewrite::for_cited_conditions_with_graph(map, selected, ambient)
                    .proposition(&goal);
                assert_eq!(
                    result.literal_condition(),
                    decision.map(|value| (value, truth))
                );
                assert!(!root.has_cached_native_argument());
            }
        }
    }
}

#[test]
fn stored_offset_equality_keeps_written_sums_and_uses_graph_evidence() {
    let _session = VerificationSession::enter();
    let [a, b] = [99839, 99840].map(offset);
    let sum = |a: &AddressOffset| AddressOffset::raw_add(a.clone(), AddressOffset::constant(0));
    let [left, right] = [sum(&a), sum(&b)];
    let root =
        KernelTerm::address_offset_equal_raw([left.shared().clone(), right.shared().clone()]);
    let source = StoredConditionTerm::from_root(root.clone()).unwrap();
    let mut graph = EqualityGraph::default();
    graph.add_offset_equality(&left, &right);
    let conditions = HashMap::new();

    for truth in [false, true] {
        let goal = Proposition::condition_is(source.clone(), truth);
        let mut rewrite = TermRewrite::for_pointer_offset_exact(&a, &b);
        let Proposition::ConditionIs(result, polarity) = rewrite.proposition(&goal) else {
            panic!("expected an offset equality");
        };
        assert!(rewrite.changed);
        assert_eq!(polarity, truth);
        assert_eq!(
            result.operand_view().pointer_offsets().unwrap(),
            [right.shared().clone(), right.shared().clone()]
        );
        assert!(!result.root().unwrap().has_cached_native_argument());
        assert_eq!(
            TermRewrite::for_conditions_with_graph(&conditions, &graph)
                .proposition(&goal)
                .literal_condition(),
            Some((true, truth))
        );
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn stored_pointer_words_supply_order_guards_and_graph_operands() {
    let _session = VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(99834)),
        ProgramType::Int32Pointer,
    );
    let [a, b] = [99835, 99836].map(|id| OldMachineTerm::var(Variable(id)));
    let source = KernelTerm::pointer_equal_raw([&a, &b].map(|word| {
        pointer
            .clone()
            .with_address(
                Address::from_integer_address(crate::kernel::MachineOperandView::Old(&word))
                    .expect("test value reconstructs a numeric address"),
            )
            .into_shared()
    }));
    let goal = Proposition::condition_is(
        StoredConditionTerm::from_root(source.clone()).unwrap(),
        false,
    );
    assert_eq!(
        TermRewrite::conditional_guards(&goal),
        [
            StoredConditionTerm::uint64_less_equal(a.clone(), b.clone()),
            StoredConditionTerm::uint64_less_than(a.clone(), b.clone()),
        ]
        .map(StoredConditionTerm::from)
    );
    let conditions = HashMap::new();
    let mut graph = EqualityGraph::default();
    let Proposition::ConditionIs(symbolic, false) =
        TermRewrite::for_conditions_with_graph(&conditions, &graph).proposition(&goal)
    else {
        panic!("expected the original truth polarity");
    };
    let root = symbolic.root().expect("stored word equality");
    assert!(matches!(
        root.node(),
        KernelTermNode::BoolCompare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            ..
        }
    ));
    assert!(!root.has_cached_native_argument());
    graph.add_uint64_equality(&a, &b);
    assert_eq!(
        TermRewrite::for_conditions_with_graph(&conditions, &graph)
            .proposition(&goal)
            .literal_condition(),
        Some((true, false))
    );
    assert!(!source.has_cached_native_argument());
}

#[test]
fn graph_condition_reduction_keeps_unknown_equalities_and_branches_isolated() {
    let empty = HashMap::new();
    let parent = EqualityGraph::default();
    let mut branch = parent.clone();
    branch.add_offset_equality(&offset(51).clone(), &offset(52).clone());
    assert_eq!(
        TermRewrite::for_conditions_with_graph(&empty, &branch).bits(&choice()),
        OldMachineTerm::constant(7)
    );
    assert_eq!(
        TermRewrite::for_conditions_with_graph(&empty, &parent).bits(&choice()),
        choice()
    );
    // Other rewriting clients do not acquire ambient semantics.
    assert_eq!(
        TermRewrite::for_conditions(&empty).bits(&choice()),
        choice()
    );
}

#[test]
fn graph_condition_reduction_preserves_all_binder_bodies() {
    check_binder_bodies(false);
    check_binder_bodies(true);
}

fn check_binder_bodies(scalar: bool) {
    let guard = || {
        if scalar {
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(Variable(51)),
                OldMachineTerm::var(Variable(52)),
            )
        } else {
            guard()
        }
    };
    let choice = || OldMachineTerm::If {
        condition: guard(),
        then_term: Box::new(OldMachineTerm::constant(7)),
        else_term: Box::new(OldMachineTerm::constant(0)),
    };
    let mut graph = graph();
    graph.add_int32_equality(
        &OldMachineTerm::var(Variable(51)),
        &OldMachineTerm::var(Variable(52)),
    );
    let cited = HashMap::from([(guard(), true)]);
    let native = HashMap::new();
    let empty = HashMap::new();
    let machine_fold = OldMachineTerm::RangeFold {
        start: Box::new(OldMachineTerm::constant(0)),
        end: Box::new(OldMachineTerm::constant(2)),
        initial: Box::new(OldMachineTerm::constant(0)),
        accumulator: Variable(60),
        item: Variable(51),
        body: Box::new(choice()),
    };
    let integer_body = IntegerTerm::from_machine(
        MachineIntegerType::Int32,
        crate::kernel::MachineOperandView::Old(&choice()),
    )
    .unwrap();
    let integer_fold = IntegerTerm::RangeFold {
        index: IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
            end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(2)),
        },
        initial: IntegerTerm::constant_i64(0).into(),
        accumulator: Variable(60),
        item: Variable(51),
        body: integer_body.clone().into(),
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
        name: "Case".into(),
        fields: vec![AlgebraicValueType::Program(ProgramType::Int32)],
    }]
    .into();
    let value_type = AlgebraicValueType::Algebraic {
        name: "GraphScope".into(),
        arguments: vec![],
    };
    let algebraic_type = AlgebraicType {
        rigid: false,
        name: "GraphScope".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            value_type, variants,
        )]))),
    };
    let scrutinee = AlgebraicTerm {
        algebraic_type,
        node: AlgebraicTermNode::Variable(Variable(70)),
    };
    let binding = AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(51));
    let machine_match = OldMachineTerm::AlgebraicMatch {
        scrutinee: Box::new(scrutinee.clone()),
        arms: vec![AlgebraicBitvectorMatchArm {
            binding_names: Default::default(),
            variant: "Case".into(),
            bindings: vec![binding.clone()],
            body: choice(),
        }],
    };
    let integer_match = IntegerTerm::AlgebraicMatch {
        scrutinee: Box::new(scrutinee),
        arms: vec![AlgebraicIntegerMatchArm {
            binding_names: Default::default(),
            variant: "Case".into(),
            bindings: vec![binding],
            body: integer_body.into(),
        }],
    };
    let quantified = crate::kernel::quantifiers::test_forall(
        Default::default(),
        Variable(51),
        Sort::ProgramInt32,
        Proposition::condition_is(guard(), true),
    );
    // Both cited facts and graph facts are from the enclosing scope.
    for conditions in [&empty, &cited] {
        for graph in [None, Some(&graph)] {
            let mut rewrite = TermRewrite::for_decided_guards(&native, conditions);
            rewrite.equality_graph = graph;
            assert_eq!(rewrite.bits(&machine_fold), machine_fold);
            assert_eq!(rewrite.integer(&integer_fold), integer_fold);
            assert_eq!(rewrite.bits(&machine_match), machine_match);
            assert_eq!(rewrite.integer(&integer_match), integer_match);
            assert_eq!(rewrite.proposition(&quantified), quantified);
        }
    }
}

#[test]
fn int32_graph_conditions_do_not_cross_sorts_or_admit_disequality() {
    let a = OldMachineTerm::var(Variable(81));
    let b = OldMachineTerm::var(Variable(82));
    let c = OldMachineTerm::var(Variable(83));
    let context = PureFactContext::new()
        .assume_condition_field(StoredConditionTerm::int32_equal(a.clone(), b.clone()), true)
        .assume_condition_field(
            StoredConditionTerm::int32_equal(b.clone(), c.clone()),
            false,
        );
    let empty = HashMap::new();
    let mut rewrite = TermRewrite::for_conditions_with_graph(&empty, &context.equality_graph);
    assert_eq!(
        rewrite
            .rewrite_written_field(&StoredConditionTerm::int32_equal(a.clone(), b.clone()))
            .operand_view()
            .constant(),
        Some(true)
    );
    for condition in [
        StoredConditionTerm::int32_equal(b.clone(), c),
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&a),
                crate::kernel::MachineOperandView::Old(&b),
            ],
        ),
        crate::kernel::IntegerComparisonOperator::Equal.written(
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                crate::kernel::MachineOperandView::Old(&a),
            )
            .unwrap()
            .into(),
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                crate::kernel::MachineOperandView::Old(&b),
            )
            .unwrap()
            .into(),
        ),
    ] {
        let proposition = Proposition::condition_is(condition, true);
        assert_eq!(rewrite.proposition(&proposition), proposition);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/graph_condition_tests.rs");
}

#[test]
fn exact_bool_replacement_matches_stored_pointer_equalities_in_written_order() {
    let _session = VerificationSession::enter();
    let addresses = [99853, 99854].map(|id| Address::symbolic(Variable(id)));
    let offsets = [99855, 99856].map(offset);
    let pointers = [3, 4].map(|count| {
        Pointer::new(addresses[0].clone(), ProgramType::Int32Pointer)
            .with_element_count(OldMachineTerm::uint64_constant(count))
    });
    let after = KernelTerm::checked_call(KernelType::Bool, "after_pointer_equation".into(), vec![]);
    for root in [
        KernelTerm::address_equal_raw(addresses.each_ref().map(|a| a.shared().clone())),
        KernelTerm::address_offset_equal_raw(offsets.each_ref().map(|a| a.shared().clone())),
        KernelTerm::pointer_equal_raw(pointers.each_ref().map(|a| a.shared().clone())),
    ] {
        let from = crate::kernel::StoredConditionTerm::from_root(root.clone())
            .ok_or("Boolean term")
            .unwrap();
        let reversed = from.mirrored_pointer_equality().unwrap();
        for truth in [false, true] {
            let goal = Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                truth,
            );
            for replacement in [
                after.clone(),
                KernelTerm::boolean_if_raw([
                    after.clone(),
                    KernelTerm::boolean_literal(false),
                    KernelTerm::boolean_literal(true),
                ]),
            ] {
                let equality = Proposition::condition_is(
                    StoredConditionTerm::from_root(KernelTerm::boolean_equal([
                        root.clone(),
                        replacement.clone(),
                    ]))
                    .unwrap(),
                    true,
                );
                let rewritten =
                    crate::kernel::proof::equality_rewrite::rewrite_proposition_by_exact_equality(
                        &goal,
                        &equality,
                        std::slice::from_ref(&equality),
                    )
                    .unwrap();
                assert_eq!(
                    rewritten,
                    BooleanOperandView::Shared(&replacement).truth_claim(truth)
                );
                let mut rewrite = TermRewrite::for_condition_operands(
                    reversed.operand_view(),
                    BooleanOperandView::Shared(&replacement),
                );
                assert_eq!(rewrite.proposition(&goal), goal);
                assert!(!rewrite.changed);
                assert!(!root.has_cached_native_argument());
            }
        }
    }
}

#[test]
fn rewriting_a_bool_claim_keeps_the_lowerings_truth_polarity() {
    let from = KernelTerm::checked_call(KernelType::Bool, "before".into(), vec![]);
    let after = KernelTerm::checked_call(KernelType::Bool, "after".into(), vec![]);
    let replacement = KernelTerm::boolean_if_raw([
        after.clone(),
        KernelTerm::boolean_literal(false),
        KernelTerm::boolean_literal(true),
    ]);
    for truth in [false, true] {
        let claim =
            Proposition::condition_is(StoredConditionTerm::from_root(from.clone()).unwrap(), truth);
        let rewritten = TermRewrite::for_condition_operands(
            BooleanOperandView::Shared(&from),
            BooleanOperandView::Shared(&replacement),
        )
        .proposition(&claim);
        assert_eq!(
            rewritten,
            Proposition::condition_is(
                StoredConditionTerm::from_root(after.clone()).unwrap(),
                !truth
            )
        );
    }
}

#[test]
fn exact_equation_rewrites_shared_calls_and_preserves_both_polarities() {
    let _session = VerificationSession::enter();
    let call = |name: &str| KernelTerm::checked_call(KernelType::Bool, name.into(), vec![]);
    let before = call("before_stored");
    let after = call("after_stored");
    let other = call("other_stored");
    let replacement = KernelTerm::boolean_if_raw([
        after.clone(),
        KernelTerm::boolean_literal(false),
        KernelTerm::boolean_literal(true),
    ]);
    let subject = KernelTerm::boolean_equal_raw([before.clone(), other.clone()]);
    for truth in [false, true] {
        let rewrite = |root: &KernelTerm| {
            TermRewrite::for_condition_operands(
                BooleanOperandView::Shared(&before),
                BooleanOperandView::Shared(&replacement),
            )
            .proposition(&Proposition::condition_is(
                StoredConditionTerm::from_root(root.clone()).unwrap(),
                truth,
            ))
        };
        assert_eq!(
            rewrite(&before),
            Proposition::condition_is(
                StoredConditionTerm::from_root(after.clone()).unwrap(),
                !truth
            )
        );
        let flag = crate::kernel::StoredConditionTerm::variable(Variable(93045));
        let written = flag.clone();
        let mut from_flag = TermRewrite::for_condition_operands(
            flag.operand_view(),
            BooleanOperandView::Shared(&replacement),
        );
        assert_eq!(
            from_flag.proposition(&Proposition::condition_is(written, truth)),
            Proposition::condition_is(
                StoredConditionTerm::from_root(after.clone()).unwrap(),
                !truth
            )
        );
        assert!(from_flag.changed);
        let expected = KernelTerm::boolean_equal_raw([replacement.clone(), other.clone()]);
        assert_eq!(
            rewrite(&subject),
            Proposition::condition_is(StoredConditionTerm::from_root(expected).unwrap(), truth)
        );
    }
}

#[test]
fn algebraic_substitution_reaches_call_arguments_inside_boolean_equations() {
    let _session = VerificationSession::enter();
    let from = crate::kernel::KernelMatch::test_scrutinee(vec![]);
    let mut to = from.clone();
    to.node = AlgebraicTermNode::Variable(Variable(93046));
    let call = |argument: &AlgebraicTerm| {
        let application = SharedPureApplication::intern(
            "algebraic_equation_guard".into(),
            vec![PureFunctionArgument::algebraic(argument.clone())],
        );
        KernelTermImport::for_exact_field_inputs().boolean_call(&application)
    };
    let original = call(&from);
    let flag = KernelTerm::variable(KernelType::Bool, Variable(93047));
    let equation = |call: &KernelTerm| {
        StoredConditionTerm::from_root(KernelTerm::boolean_equal_raw([call.clone(), flag.clone()]))
            .unwrap()
    };
    let subject = equation(&original);
    let expected = equation(&call(&to));
    for polarity in [false, true] {
        let rewritten = TermRewrite::new(&from, &to)
            .proposition(&Proposition::condition_is(subject.clone(), polarity));
        assert_eq!(
            rewritten,
            Proposition::condition_is(expected.clone(), polarity)
        );
    }
}

#[test]
fn collected_call_guard_uses_its_decided_value_for_either_polarity() {
    let _session = VerificationSession::enter();
    let call = KernelTerm::checked_call(KernelType::Bool, "selected_guard".into(), vec![]);
    let guard = StoredConditionTerm::from_root(call.clone()).unwrap();
    let proposition = Proposition::condition_is(guard.clone(), true);
    assert_eq!(
        TermRewrite::conditional_guards(&proposition),
        std::slice::from_ref(&guard)
    );
    for truth in [false, true] {
        let native = HashMap::new();
        let logical = HashMap::from([(guard.clone(), truth)]);
        let reduced = TermRewrite::for_decided_guards(&native, &logical).proposition(&proposition);
        assert_eq!(
            reduced,
            Proposition::condition_is(StoredConditionTerm::constant(truth), true)
        );
    }
}

#[test]
fn stored_algebraic_constructor_equality_rewrites_only_its_selected_operand() {
    let _session = VerificationSession::enter();
    let scrutinee = crate::kernel::KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
        ProgramType::Int32,
    )]);
    let equation = |field| {
        let mut constructor = scrutinee.clone();
        constructor.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(crate::kernel::int32(field))],
        };
        StoredConditionTerm::algebraic_equal(&scrutinee, &constructor)
    };
    let word = OldMachineTerm::var(Variable(93060));
    let other = OldMachineTerm::var(Variable(93061));
    let value = OldMachineTerm::constant(7);
    let subject = equation(word.clone());
    let expected = equation(value.clone());
    let uncited = equation(other.clone());
    let native = HashMap::new();
    for exported in [false, true] {
        let subject = if exported {
            let root = subject.root().unwrap();
            for child in root.children() {
                KernelTermExport::default().algebraic(child).unwrap();
            }
            KernelTermExport::stored_condition(root).unwrap()
        } else {
            subject.clone()
        };
        let word_root = crate::kernel::proof::term_rewrite::written_source_root(&word);
        let value_replacement =
            crate::kernel::proof::term_rewrite::written_replacement_root(&value);
        let mut rewrite = TermRewrite::for_bits_checked(&word_root, &value_replacement);
        assert_eq!(rewrite.rewrite_written_field(&subject), expected);
        assert!(rewrite.changed);
        assert_eq!(rewrite.refusal(), None);
        let other_root = crate::kernel::proof::term_rewrite::written_source_root(&other);
        let value_replacement =
            crate::kernel::proof::term_rewrite::written_replacement_root(&value);
        let mut absent = TermRewrite::for_bits_checked(&other_root, &value_replacement);
        assert_eq!(absent.rewrite_written_field(&subject), subject);
        assert!(!absent.changed);
        for truth in [true, false] {
            let cited = HashMap::from([(subject.clone(), truth)]);
            assert_eq!(
                TermRewrite::for_decided_guards(&native, &cited)
                    .rewrite_written_field(&subject)
                    .operand_view()
                    .constant(),
                Some(truth)
            );
            let unrelated = HashMap::from([(uncited.clone(), truth)]);
            assert_eq!(
                TermRewrite::for_decided_guards(&native, &unrelated)
                    .rewrite_written_field(&subject),
                subject
            );
        }
    }
}
