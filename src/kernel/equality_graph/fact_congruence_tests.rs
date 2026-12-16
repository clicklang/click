use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms::{
    binary_root, conditions, folded_add, int32_index, int32_literal, int32_value, int32_var,
    root_condition, scale_int32_root, scale_int64_root, shared_machine, uint64_literal, uint64_var,
};

fn var(id: u64) -> KernelTerm {
    int32_var(Variable(id))
}
fn call(name: &str, arguments: Vec<PureFunctionArgument>) -> KernelTerm {
    crate::kernel::test_terms::click_call(
        name,
        arguments,
        crate::kernel::DeclaredResultType::int32(),
    )
}
fn scalar(term: KernelTerm) -> PureFunctionArgument {
    PureFunctionArgument::from(int32_index(term))
}
fn eq(a: KernelTerm, b: KernelTerm) -> Proposition {
    Proposition::condition_is(root_condition::int32_equal(a, b), true)
}
fn pointer(name: &str) -> Address {
    Address::new(name.into(), AddressOffset::constant(0))
}
fn array(memory: &SymbolicMemory, p: Address, element_type: ProgramType) -> PureFunctionArgument {
    PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
        pointer: ProgramValue::Pointer(Pointer::new(p, ProgramType::Int32Pointer)),
        element_type,
    }
}

#[test]
fn overflow_congruence_reads_exact_scalar_arguments_in_written_order() {
    use crate::kernel::{
        BooleanOperandView, KernelTerm, KernelTermImport, OverflowOperation, SharedPureApplication,
    };
    let _session = VerificationSession::enter();
    let [left, right] = [998_974, 998_975].map(var);
    let format = MachineIntegerType::Int32;
    let name = "written_overflow_operand";
    let values = [int32_value(left.clone()), int32_value(right.clone())];
    let scalar = crate::kernel::test_terms::retained_scalar_application(name, values.clone());
    let shared = SharedPureApplication::intern(
        name.into(),
        values.into_iter().map(PureFunctionArgument::from).collect(),
    );
    for (application, retained) in [(scalar, true), (shared, false)] {
        let call = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
        let [a, b] = call.children() else {
            panic!("both scalar inputs are retained");
        };
        assert!(!a.is_shared_machine_operand());
        assert!(!b.is_shared_machine_operand());
        let written = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [a.clone(), b.clone()],
        );
        let reversed = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [b.clone(), a.clone()],
        );
        let mut graph = EqualityGraph::default();
        assert!(graph.add_condition(
            &conditions::signed_add_overflows(left.clone(), right.clone()),
            false
        ));
        assert!(graph.knows_bool_value(BooleanOperandView::Shared(&written), false));
        assert!(!graph.knows_bool_value(BooleanOperandView::Shared(&written), true));
        assert!(!graph.knows_bool_value(BooleanOperandView::Shared(&reversed), false));
        for index in 0..2 {
            assert_eq!(
                application.written_machine_argument(index).is_some(),
                retained
            );
            assert!(!application.has_written_scalar_argument_output(index));
        }
        assert!(!application.has_native_call_output());
    }
}

#[test]
fn fact_lookup_uses_late_equalities_through_nested_applications() {
    let f = |x| call("f", vec![scalar(x)]);
    let g = |x| call("g", vec![scalar(f(x))]);
    let held = eq(g(var(1)), var(3));
    let required = eq(g(var(2)), var(4));
    let context = PureFactContext::new().assume_proposition(held);
    assert!(!context.contains_known(&required));
    let context = context
        .assume_proposition(eq(var(1), var(2)))
        .assume_proposition(eq(var(3), var(4)));
    assert!(context.contains_known(&required));
    assert!(!context.contains_assumed_exact(&required));
    assert!(!context.contains_known(&eq(call("other", vec![scalar(f(var(2)))]), var(4))));
    assert!(!context.contains_known(&eq(var(1), var(3)))); // no injectivity
}

#[test]
fn fact_lookup_transports_comparisons_and_negative_facts_without_arithmetic_search() {
    let held = Proposition::condition_is(root_condition::signed_less_than(var(10), var(11)), false);
    let required =
        Proposition::condition_is(root_condition::signed_less_than(var(12), var(13)), false);
    let context = PureFactContext::new()
        .assume_proposition(held)
        .assume_proposition(eq(var(10), var(12)))
        .assume_proposition(eq(var(11), var(13)));
    assert!(context.contains_known(&required));
    assert!(!context.contains_known(&Proposition::condition_is(
        root_condition::signed_less_than(var(12), var(13)),
        true
    )));
    assert!(!context.contains_known(&Proposition::condition_is(
        root_condition::signed_less_equal(var(12), var(13)),
        false
    )));
}

#[test]
fn fact_lookup_preserves_branch_restriction_and_contradiction() {
    let source =
        Proposition::condition_is(root_condition::signed_less_than(var(20), var(21)), true);
    let target =
        Proposition::condition_is(root_condition::signed_less_than(var(22), var(21)), true);
    let alias = eq(var(20), var(22));
    let parent = PureFactContext::new().assume_proposition(source.clone());
    let child = parent.clone().assume_proposition(alias.clone());
    assert!(child.contains_known(&target));
    assert!(!parent.contains_known(&target));
    assert!(
        !PureFactContext::new()
            .assume_proposition(alias)
            .contains_known(&target)
    );
    assert!(
        !child
            .restricted_to_stored_facts(
                &[(root_condition::signed_less_than(var(20), var(21)), true)],
                &[]
            )
            .contains_known(&target)
    );
    let replaced =
        child.assume_condition_field(root_condition::signed_less_than(var(20), var(21)), false);
    assert!(replaced.is_inconsistent());
    assert!(replaced.contains_known(&source));
    assert!(replaced.contains_known(&target));
}

#[test]
fn pure_application_arguments_keep_states_types_and_argument_order() {
    let _session = VerificationSession::enter();
    let memory = SymbolicMemory::new().with_block("p", 4).with_block("q", 4);
    let changed = memory.clone().store(pointer("p"), int32_value(var(34)));
    let f = |memory: &SymbolicMemory, p, ty| call("f", vec![array(memory, p, ty)]);
    let held = eq(f(&memory, pointer("p"), ProgramType::Int32), var(30));
    let context = PureFactContext::new()
        .assume_proposition(held)
        .assume_condition(
            StoredConditionTerm::written_address_equal(&pointer("p"), &pointer("q")),
            true,
        );
    assert!(!context.contains_known(&eq(f(&memory, pointer("q"), ProgramType::Int32), var(30))));
    let context = context.assume_condition(
        StoredConditionTerm::written_pointer_equal(
            &Pointer::new(pointer("p"), ProgramType::Int32Pointer),
            &Pointer::new(pointer("q"), ProgramType::Int32Pointer),
        ),
        true,
    );
    assert!(context.contains_known(&eq(f(&memory, pointer("q"), ProgramType::Int32), var(30))));
    assert!(!context.contains_known(&eq(f(&changed, pointer("q"), ProgramType::Int32), var(30))));
    assert!(!context.contains_known(&eq(f(&memory, pointer("q"), ProgramType::UInt32), var(30))));
    let lhs = call("pair", vec![scalar(var(31)), scalar(var(32))]);
    let rhs = call("pair", vec![scalar(var(32)), scalar(var(31))]);
    assert!(!context.contains_known(&eq(lhs, rhs)));
}

#[test]
fn fact_congruence_keeps_predicate_truth_out_of_resource_equality_history() {
    let mut base = EqualityGraph::default();
    let condition = root_condition::signed_less_than(var(40), var(41));
    base.add_condition(&condition, true);
    let mut derived = base.clone();
    let mut child = base.clone();
    child.add_int32_equality(&var(40), &var(42));
    let value_checkpoint = child.input_key();
    child.add_condition(&root_condition::signed_less_than(var(42), var(43)), false);
    assert!(value_checkpoint == child.input_key());
    assert!(child.knows_bool_value(
        root_condition::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(derived.append_inputs_from(&child));
    assert!(!derived.knows_bool_value(
        root_condition::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(!base.knows_bool_value(
        root_condition::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(derived.knows_bool_value(
        root_condition::signed_less_than(var(42), var(41)).producer_view(),
        true
    ));
    assert!(!base.knows_bool_value(
        root_condition::signed_less_than(var(42), var(41)).producer_view(),
        true
    ));
}

#[test]
fn fact_lookup_uses_pointer_read_congruence_after_a_late_address_alias() {
    let _session = VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new());
    let a = Address::symbolic(Variable(72));
    let b = Address::symbolic(Variable(73));
    let f = |address: &Address| {
        call(
            "tag",
            vec![PureFunctionArgument::from(ProgramValue::Pointer(
                Pointer::new(
                    Address::loaded_value(&memory, address),
                    ProgramType::Int32Pointer,
                ),
            ))],
        )
    };
    let source = eq(f(&a), var(71));
    let target = eq(f(&b), var(71));
    let context = PureFactContext::new().assume_proposition(source.clone());
    assert!(!context.contains_known(&target));
    let alias = Proposition::condition_is(StoredConditionTerm::address_equal(&a, &b), true);
    let context = context.assume_proposition(alias.clone());
    assert!(context.contains_known(&target));
    assert!(
        !PureFactContext::new()
            .assume_proposition(alias)
            .contains_known(&target)
    );
}

#[test]
fn signed_addition_definedness_follows_early_and_late_operand_equalities() {
    let source = conditions::signed_add_overflows(var(60000), var(60001));
    let target = conditions::signed_add_overflows(var(60002), var(60003));
    let aliases = [eq(var(60000), var(60002)), eq(var(60001), var(60003))];
    for early in [false, true] {
        for truth in [false, true] {
            let mut facts = PureFactContext::new();
            if early {
                for alias in &aliases {
                    facts = facts.assume_proposition(alias.clone());
                }
            }
            facts = facts.assume_condition_field(source.clone(), truth);
            if !early {
                assert_eq!(facts.decide_boolean_operand(target.producer_view()), None);
                for alias in &aliases {
                    facts = facts.assume_proposition(alias.clone());
                }
            }
            assert_eq!(
                facts.decide_boolean_operand(target.producer_view()),
                Some(truth)
            );
            assert_eq!(
                facts.decide_boolean_operand(
                    conditions::signed_add_overflows(var(60003), var(60002)).producer_view()
                ),
                Some(truth)
            );
            assert!(facts.contains_known(&Proposition::condition_is(target.clone(), truth)));
            assert!(!facts.contains_known(&Proposition::condition_is(target.clone(), !truth)));
            assert_eq!(
                facts.decide_boolean_operand(
                    conditions::signed_subtract_overflows(var(60002), var(60003)).producer_view()
                ),
                None
            );
            assert_eq!(
                facts.decide_boolean_operand(
                    conditions::overflows(
                        MachineIntegerType::Int64,
                        crate::kernel::OverflowOperation::Add,
                        &var(60002).with_machine_observation_type(MachineIntegerType::Int64),
                        &var(60003).with_machine_observation_type(MachineIntegerType::Int64),
                    )
                    .producer_view()
                ),
                None
            );
        }
    }
}

#[test]
fn signed_addition_definedness_stays_scoped() {
    let source = Proposition::condition_is(
        conditions::signed_add_overflows(var(60100), var(60101)),
        false,
    );
    let target = conditions::signed_add_overflows(var(60102), var(60101));
    let alias = eq(var(60100), var(60102));
    let parent = PureFactContext::new().assume_proposition(source.clone());
    let child = parent.clone().assume_proposition(alias.clone());
    assert_eq!(
        child.decide_boolean_operand(target.producer_view()),
        Some(false)
    );
    assert_eq!(parent.decide_boolean_operand(target.producer_view()), None);
    let alias_only = PureFactContext::new().assume_proposition(alias);
    assert_eq!(
        alias_only.decide_boolean_operand(target.producer_view()),
        None
    );
}

fn coordinate_pointer(block: AddressBase, id: u64) -> Address {
    Address::new(block, AddressOffset::variable(Variable(id)))
}

#[test]
fn pointer_disequality_projects_only_through_a_witnessed_common_base() {
    for alias_first in [false, true] {
        for block in [AddressBase::ExternalArgument, "allocated".into()] {
            let source = Address::symbolic(Variable(70999));
            let left = coordinate_pointer(block.clone(), 71000);
            let right = coordinate_pointer(block, 71001);
            let alias = Proposition::condition_is(
                StoredConditionTerm::address_equal(&source.clone(), &left.clone()),
                true,
            );
            let distinct = Proposition::condition_is(
                StoredConditionTerm::address_equal(&source.clone(), &right.clone()),
                false,
            );
            let goal = Proposition::condition_is(
                StoredConditionTerm::address_offset_equal(
                    &left.offset.clone(),
                    &right.offset.clone(),
                ),
                false,
            );
            let parent = PureFactContext::new().assume_proposition(if alias_first {
                alias.clone()
            } else {
                distinct.clone()
            });
            assert!(!parent.contains_known(&goal));
            let child = parent.clone().assume_proposition(if alias_first {
                distinct.clone()
            } else {
                alias.clone()
            });
            assert!(child.contains_known(&goal));
            assert!(child.contains_known(&Proposition::condition_is(
                StoredConditionTerm::address_offset_equal(
                    &right.offset.clone(),
                    &left.offset.clone()
                ),
                false
            )));
            assert!(!parent.contains_known(&goal));
        }
    }
    let distinct = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&pointer("allocation-a"), &pointer("allocation-b")),
        false,
    );
    assert!(!distinct.contains_known(&Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(
            &AddressOffset::constant(0),
            &AddressOffset::constant(0)
        ),
        false
    )));
}

#[test]
fn pointer_disequality_follows_a_new_base_witness_on_the_kept_class() {
    let source = Address::symbolic(Variable(71999));
    let mut facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(
            &source.clone(),
            &coordinate_pointer("storage".into(), 72000),
        ),
        false,
    );
    for i in 0..8 {
        facts = facts.assume_condition_field(
            StoredConditionTerm::address_equal(
                &source.clone(),
                &Address::symbolic(Variable(72100 + i)),
            ),
            true,
        );
    }
    facts = facts.assume_condition_field(
        StoredConditionTerm::address_equal(&source, &coordinate_pointer("storage".into(), 72001)),
        true,
    );
    assert!(facts.contains_known(&Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(
            &AddressOffset::variable(Variable(72000)),
            &AddressOffset::variable(Variable(72001))
        ),
        false
    )));
}

#[test]
fn pointer_disequality_projection_follows_offset_class_merges() {
    let source = Address::symbolic(Variable(76000));
    let left = coordinate_pointer(AddressBase::ExternalArgument, 76001);
    let right = coordinate_pointer(AddressBase::ExternalArgument, 76002);
    let replacement = coordinate_pointer(AddressBase::ExternalArgument, 76003);
    let parent = PureFactContext::new()
        .assume_condition_field(
            StoredConditionTerm::address_equal(&source.clone(), &left.clone()),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::address_equal(&source, &right.clone()),
            false,
        );
    let goal = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(
            &replacement.offset.clone(),
            &right.offset.clone(),
        ),
        false,
    );
    assert!(!parent.contains_known(&goal));
    let alias = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(
            &left.offset.clone(),
            &replacement.offset.clone(),
        ),
        true,
    );
    let child = parent.clone().assume_proposition(alias.clone());
    assert!(child.contains_known(&goal));
    assert!(!parent.contains_known(&goal));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/fact_congruence_tests.rs");
}

#[test]
fn pointer_comparison_preserves_base_evidence_through_aliases_and_scopes() {
    for alias_first in [false, true] {
        for query_first in [false, true] {
            let left = coordinate_pointer(AddressBase::ExternalArgument, 77001);
            let right = coordinate_pointer(AddressBase::ExternalArgument, 77002);
            let alias_pointer = Address::symbolic(Variable(77003));
            let source = Proposition::condition_is(
                StoredConditionTerm::address_equal(&left.clone(), &right.clone()),
                false,
            );
            assert!(matches!(
                &source, condition_source_0 @ Proposition::ConditionIs(_, false) if condition_source_0.written_address_equality().is_some()));
            let alias = Proposition::condition_is(
                StoredConditionTerm::address_equal(&right.clone(), &alias_pointer.clone()),
                true,
            );
            let goal = Proposition::condition_is(
                StoredConditionTerm::address_equal(&left.clone(), &alias_pointer.clone()),
                false,
            );
            let parent = PureFactContext::new().assume_proposition(if alias_first {
                alias.clone()
            } else {
                source.clone()
            });
            if query_first {
                assert!(!parent.contains_known(&goal));
            }
            let child = parent.clone().assume_proposition(if alias_first {
                source.clone()
            } else {
                alias.clone()
            });
            assert!(child.contains_known(&goal));
            assert!(child.contains_known(&Proposition::condition_is(
                StoredConditionTerm::address_equal(&alias_pointer, &left.clone()),
                false
            )));
            assert!(child.contains_known(&Proposition::condition_is(
                StoredConditionTerm::address_offset_equal(
                    &left.offset.clone(),
                    &right.offset.clone()
                ),
                false
            )));
            assert!(!parent.contains_known(&goal));
            assert!(
                !PureFactContext::new()
                    .assume_proposition(alias)
                    .contains_known(&goal)
            );
            assert!(!child.contains_known(&Proposition::condition_is(
                StoredConditionTerm::address_equal(
                    &left,
                    &coordinate_pointer("other".into(), 77002)
                ),
                false
            )));
        }
    }
}

// Reduced from the expanded zlib cursor join: two symbolic loop values meet
// a native C argument through signed prefix counts and a native length.
fn selected_cursor_chain() -> (Proposition, Vec<Proposition>) {
    let total = uint64_var(Variable(2));
    let remaining = uint64_var(Variable(1_000_002));
    let after = binary_root!(UInt64, Subtract, remaining.clone(), uint64_literal(5552));
    let prefix = |remaining: KernelTerm| {
        call(
            "prefix",
            vec![
                PureFunctionArgument::from(shared_machine(
                    MachineIntegerType::UInt64,
                    total.clone(),
                )),
                PureFunctionArgument::from(shared_machine(MachineIntegerType::UInt64, remaining)),
            ],
        )
    };
    let first = prefix(remaining);
    let count = prefix(after.clone());
    let sum = binary_root!(Int32, Add, first.clone(), int32_literal(5552));
    let difference = binary_root!(UInt64, Subtract, total.clone(), after);
    let original = Pointer::new(
        Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(100_001)), 1),
        ),
        ProgramType::UInt8Pointer,
    );
    let batch = Pointer::new(
        Address::symbolic(Variable(1_000_001)),
        ProgramType::UInt8Pointer,
    );
    let cursor_base = Pointer::new(
        Address::symbolic(Variable(1_000_005)),
        ProgramType::UInt8Pointer,
    );
    let cursor = cursor_base
        .clone()
        .with_address(cursor_base.address().offset_by_bytes(16));
    let at_first = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            scale_int32_root(first.clone(), 1),
        )));
    let at_sum = original.address().with_offset(AddressOffset::add(
        original.address().offset.clone(),
        scale_int32_root(sum.clone(), 1),
    ));
    let at_count = original.address().with_offset(AddressOffset::add(
        original.address().offset.clone(),
        scale_int32_root(count.clone(), 1),
    ));
    let target = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            scale_int64_root(difference, 1, true),
        )));
    let full = |left: Pointer, right: Pointer| {
        Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&left, &right),
            true,
        )
    };
    let address = |left: Address, right: Address| {
        Proposition::condition_is(
            StoredConditionTerm::written_address_equal(&left, &right),
            true,
        )
    };
    let premises = vec![
        full(
            cursor.clone(),
            batch
                .clone()
                .with_address(batch.address().offset_by_bytes(5552)),
        ),
        full(batch, at_first.clone()),
        address(at_first.address().offset_by_bytes(5552), at_sum),
        Proposition::condition_is(root_condition::int32_equal(count, sum), true),
        address(target.address().clone(), at_count),
    ];
    let goal = full(cursor, target);
    (goal, premises)
}

#[test]
fn full_pointer_queries_refresh_late_address_aliases() {
    use crate::kernel::proof::fact_reasoning::normalize_using_conditions;
    let (goal, premises) = selected_cursor_chain();
    let Proposition::ConditionIs(condition, value) = &goal else {
        unreachable!()
    };
    for indices in [[0, 1, 2, 3, 4], [2, 1, 4, 0, 3], [4, 3, 2, 1, 0]] {
        let ambient = indices.map(|index| premises[index].clone());
        let facts = crate::kernel::proof::PureFactStore::from_ordered(&ambient);
        assert!(
            condition
                .pointer_equality()
                .expect("pointer goal")
                .with_written(|pair| {
                    facts
                        .assumptions()
                        .equality_graph
                        .knows_pointer_equation(pair, *value)
                }),
            "admission order {indices:?}"
        );
        normalize_using_conditions(&goal, &premises, &facts).expect("selected cursor chain");
    }
}

#[test]
fn selected_cursor_chain_needs_its_support_and_displacement() {
    use crate::kernel::proof::{PureFactStore, fact_reasoning::normalize_using_conditions};
    let (goal, premises) = selected_cursor_chain();
    for missing in 0..premises.len() {
        let selected: Vec<_> = premises
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != missing)
            .map(|(_, p)| p.clone())
            .collect();
        let facts = PureFactStore::from_ordered(&selected);
        assert!(
            normalize_using_conditions(&goal, &selected, &facts).is_err(),
            "missing premise {missing}"
        );
    }
    let Some(([left, right], true)) = goal.written_pointer_equality() else {
        unreachable!()
    };
    let wrong = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(
            &left.clone().with_address(left.address().offset_by_bytes(1)),
            &right.clone(),
        ),
        true,
    );
    let facts = PureFactStore::from_ordered(&premises);
    assert!(normalize_using_conditions(&wrong, &premises, &facts).is_err());
}

#[test]
fn refreshed_address_aliases_do_not_establish_pointer_identity() {
    use crate::kernel::proof::{PureFactStore, fact_reasoning::normalize_using_conditions};
    let (goal, mut premises) = selected_cursor_chain();
    let Some(([left, right], true)) = premises[0].written_pointer_equality() else {
        unreachable!()
    };
    premises[0] = Proposition::condition_is(
        StoredConditionTerm::address_equal(&left.address().clone(), &right.address().clone()),
        true,
    );
    let Some(([left, right], true)) = goal.written_pointer_equality() else {
        unreachable!()
    };
    // Establish the numeric result independently of value identity.
    premises.push(Proposition::condition_is(
        StoredConditionTerm::address_equal(&left.address().clone(), &right.address().clone()),
        true,
    ));
    let facts = PureFactStore::from_ordered(&premises);
    assert!(
        facts
            .assumptions()
            .equality_graph
            .are_equal(left.address(), right.address())
    );
    assert!(normalize_using_conditions(&goal, &premises, &facts).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn selected_native_cursor_normalization_is_stable_across_context_orders() {
    use crate::kernel::proof::{PureFactStore, fact_reasoning::normalize_using_conditions};
    let original = Pointer::new(
        Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(100_001)), 1),
        ),
        ProgramType::UInt8Pointer,
    );
    let batch = Pointer::new(
        Address::symbolic(Variable(1_000_001)),
        ProgramType::UInt8Pointer,
    );
    let root = Pointer::new(
        Address::symbolic(Variable(1_000_005)),
        ProgramType::UInt8Pointer,
    );
    let cursor = root
        .clone()
        .with_address(root.address().offset_by_bytes(16));
    let first = uint64_var(Variable(10));
    let second = uint64_var(Variable(11));
    let at_first = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            scale_int64_root(first.clone(), 1, true),
        )));
    let at_second = batch
        .clone()
        .with_address(
            batch
                .address()
                .with_offset(scale_int64_root(second.clone(), 1, true)),
        );
    let sequential = original.address().with_offset(AddressOffset::add(
        at_first.address().offset.clone(),
        scale_int64_root(second.clone(), 1, true),
    ));
    let target = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            scale_int64_root(binary_root!(UInt64, Add, first, second), 1, true),
        )));
    let full = |left: Pointer, right: Pointer| {
        Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&left, &right),
            true,
        )
    };
    let premises = [
        full(cursor.clone(), at_second),
        full(batch, at_first),
        Proposition::condition_is(
            StoredConditionTerm::address_equal(&sequential, &target.address().clone()),
            true,
        ),
    ];
    let goal = full(cursor, target);
    for order in [[2, 0, 1], [0, 1, 2], [1, 2, 0]] {
        let ambient = order.map(|index| premises[index].clone());
        let facts = PureFactStore::from_ordered(&ambient);
        for attempt in 0..32 {
            normalize_using_conditions(&goal, &premises, &facts).unwrap_or_else(|error| {
                panic!("ambient order {order:?}, attempt {attempt}: {error:?}")
            });
        }
    }
    for missing in 0..premises.len() {
        let selected: Vec<_> = premises
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != missing)
            .map(|(_, premise)| premise.clone())
            .collect();
        let facts = PureFactStore::from_ordered(&selected);
        assert!(
            normalize_using_conditions(&goal, &selected, &facts).is_err(),
            "missing premise {missing}"
        );
    }
}

#[test]
fn checked_pointer_read_retention_keeps_a_simplified_address_equation() {
    let _session = VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new());
    let address = Address::symbolic(Variable(9072));
    let read = Address::loaded_value(&memory, &address);
    let named = Address::symbolic(Variable(9073));
    let value = Pointer::new(read.clone(), ProgramType::Int32Pointer).with_address(named.clone());
    let fact = crate::kernel::ExecutionPureFact::logical_read_equation(value, read.clone());
    assert!(
        matches!(&fact.proposition(), condition_source_0 @ Proposition::ConditionIs(_, true) if condition_source_0.written_address_equality().is_some())
    );
    let context = PureFactContext::new();
    let isolated = context.clone();
    let untrusted = crate::kernel::ExecutionPureFact::new(fact.proposition().clone());
    untrusted.retain_pointer_read_definition(&context);
    assert!(!context.pointers_known_equal(&named, &read));
    fact.retain_pointer_read_definition(&context);
    assert!(context.pointers_known_equal(&named, &read));
    assert!(!context.provenance_equal(&named, &read));
    assert!(!isolated.pointers_known_equal(&named, &read));
}

#[test]
fn a_fact_retained_pointer_cache_is_not_an_unconditional_read_definition() {
    let _session = VerificationSession::enter();
    let slot = Address::symbolic(Variable(987_010));
    let other = Address::symbolic(Variable(987_011));
    let stored = Pointer::new(
        Address::symbolic(Variable(987_012)),
        ProgramType::Int32Pointer,
    );
    let written = crate::kernel::test_terms::int32_literal_range(other, 0, 2);
    let separated = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(written.clone())),
        right: Box::new(Resource::Memory(
            crate::kernel::test_terms::int32_literal_range(slot.clone(), 0, 2),
        )),
    });
    let before = SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone()));
    let after = before.with_call_memory_havoc(Variable(987_013), &[written], &separated, None);
    assert_eq!(
        after.known_value(&slot),
        Some(ProgramValue::Pointer(stored.clone()))
    );
    let read = Pointer::new(
        Address::loaded_value(&intern_memory(after), &slot),
        ProgramType::Int32Pointer,
    );
    assert!(!PureFactContext::new().equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&read, &stored),
        true
    ));
}

#[test]
fn native_and_shared_word_arguments_have_the_same_typed_call_congruence() {
    let _session = VerificationSession::enter();
    let word = folded_add(var(998_730), int32_literal(3));
    let root = word.clone();
    let shared = PureFunctionArgument::from(
        crate::kernel::SharedMachineIntegerTerm::from_shared(
            crate::kernel::MachineIntegerType::Int32,
            root.clone(),
        )
        .unwrap(),
    );
    let native = PureFunctionArgument::from(int32_value(word));
    assert_eq!(native.machine_identity(), shared.machine_identity());
    let native_application =
        crate::kernel::SharedPureApplication::intern("typed_call".into(), vec![native.clone()]);
    let shared_application =
        crate::kernel::SharedPureApplication::intern("typed_call".into(), vec![shared.clone()]);
    assert_eq!(native_application, shared_application);
    assert!(native_application.written_machine_argument(0).is_none());
    assert!(shared_application.written_machine_argument(0).is_none());
    let retained = crate::kernel::SharedPureApplication::retained_slot_fixture(
        "typed_call".into(),
        &[crate::kernel::ApplicationSlot::scalar_fixture(int32_value(
            root.clone(),
        ))],
        crate::kernel::DeclaredResultType::none(),
    );
    assert_eq!(retained, shared_application);
    assert_eq!(
        retained
            .written_machine_argument(0)
            .unwrap()
            .written_operand_root(),
        Some(&root)
    );
    assert!(!retained.has_written_scalar_argument_output(0));
    for application in [&native_application, &shared_application, &retained] {
        let input = application.arguments()[0].machine_input().unwrap();
        assert_eq!(input.producer().id(), root.id());
    }
    assert!(retained.has_written_scalar_argument_output(0));
    let held = eq(call("typed_call", vec![native]), var(998_731));
    let context = PureFactContext::new().assume_proposition(held);
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(context.contains_known(&eq(call("typed_call", vec![shared]), var(998_731))));
    let unsigned = PureFunctionArgument::from(
        crate::kernel::SharedMachineIntegerTerm::from_shared(
            crate::kernel::MachineIntegerType::UInt32,
            root.with_machine_observation_type(crate::kernel::MachineIntegerType::UInt32),
        )
        .unwrap(),
    );
    assert!(!context.contains_known(&eq(call("typed_call", vec![unsigned]), var(998_731))));
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}
