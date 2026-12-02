use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::binary_node;

#[test]
fn complete_pointer_representative_exposes_a_stored_callback() {
    let _session = VerificationSession::enter();
    let ty = ProgramType::FunctionPointer(crate::kernel::CallbackSignature::UNSPECIFIED);
    let cell = Address::symbolic(Variable(998_965));
    let target = Pointer::new(Address::function("callback"), ty);
    let memory = crate::kernel::intern_memory(
        SymbolicMemory::new().store(cell.clone(), ProgramValue::Pointer(target.clone())),
    );
    let read = Pointer::from_read(Address::loaded_value(&memory, &cell), ty, &memory, &cell);
    let graph = EqualityGraph::default();
    assert_eq!(graph.pointer_value_representative(&read), target);
    let unknown = Pointer::from_read(
        Address::loaded_value(&memory, &cell.offset_by_bytes(8)),
        ty,
        &memory,
        &cell.offset_by_bytes(8),
    );
    assert_eq!(graph.pointer_value_representative(&unknown), unknown);
}

fn var(id: u64) -> OldMachineTerm {
    OldMachineTerm::var(Variable(id))
}
fn call(name: &str, arguments: Vec<PureFunctionArgument>) -> OldMachineTerm {
    OldMachineTerm::ClickFunctionApplication {
        name: name.into(),
        arguments,
    }
}
fn scalar(term: OldMachineTerm) -> PureFunctionArgument {
    PureFunctionArgument::Value(ProgramValue::Int32(term))
}
fn eq(a: OldMachineTerm, b: OldMachineTerm) -> Proposition {
    Proposition::condition_is(StoredConditionTerm::int32_equal(a, b), true)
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
    let application = SharedPureApplication::intern(
        "written_overflow_operand".into(),
        vec![scalar(left.clone()), scalar(right.clone())],
    );
    let call = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
    let [a, b] = call.children() else {
        panic!("both scalar inputs are retained");
    };
    assert!(!a.is_shared_machine_operand());
    assert!(!b.is_shared_machine_operand());
    let written =
        KernelTerm::boolean_overflow_raw(format, OverflowOperation::Add, [a.clone(), b.clone()]);
    let reversed =
        KernelTerm::boolean_overflow_raw(format, OverflowOperation::Add, [b.clone(), a.clone()]);
    let mut graph = EqualityGraph::default();
    assert!(graph.add_condition(
        &StoredConditionTerm::signed_add_overflows(left, right),
        false
    ));
    assert!(graph.knows_bool_value(BooleanOperandView::Shared(&written), false));
    assert!(!graph.knows_bool_value(BooleanOperandView::Shared(&written), true));
    assert!(!graph.knows_bool_value(BooleanOperandView::Shared(&reversed), false));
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
    let held = Proposition::condition_is(
        StoredConditionTerm::signed_less_than(var(10), var(11)),
        false,
    );
    let required = Proposition::condition_is(
        StoredConditionTerm::signed_less_than(var(12), var(13)),
        false,
    );
    let context = PureFactContext::new()
        .assume_proposition(held)
        .assume_proposition(eq(var(10), var(12)))
        .assume_proposition(eq(var(11), var(13)));
    assert!(context.contains_known(&required));
    assert!(!context.contains_known(&Proposition::condition_is(
        StoredConditionTerm::signed_less_than(var(12), var(13)),
        true
    )));
    assert!(!context.contains_known(&Proposition::condition_is(
        StoredConditionTerm::signed_less_equal(var(12), var(13)),
        false
    )));
}

#[test]
fn fact_lookup_preserves_branch_restriction_and_contradiction() {
    let source = Proposition::condition_is(
        StoredConditionTerm::signed_less_than(var(20), var(21)),
        true,
    );
    let target = Proposition::condition_is(
        StoredConditionTerm::signed_less_than(var(22), var(21)),
        true,
    );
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
                &[(
                    StoredConditionTerm::signed_less_than(var(20), var(21)),
                    true
                )],
                &[]
            )
            .contains_known(&target)
    );
    let replaced = child.assume_condition_field(
        StoredConditionTerm::signed_less_than(var(20), var(21)),
        false,
    );
    assert!(replaced.is_inconsistent());
    assert!(replaced.contains_known(&source));
    assert!(replaced.contains_known(&target));
}

#[test]
fn pure_application_arguments_keep_states_types_and_argument_order() {
    let _session = VerificationSession::enter();
    let memory = SymbolicMemory::new().with_block("p", 4).with_block("q", 4);
    let changed = memory
        .clone()
        .store(pointer("p"), ProgramValue::Int32(var(34)));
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
    let condition = StoredConditionTerm::signed_less_than(var(40), var(41));
    base.add_condition(&condition, true);
    let mut derived = base.clone();
    let mut child = base.clone();
    child.add_int32_equality(&var(40), &var(42));
    let value_checkpoint = child.input_key();
    child.add_condition(
        &StoredConditionTerm::signed_less_than(var(42), var(43)),
        false,
    );
    assert!(value_checkpoint == child.input_key());
    assert!(child.knows_bool_value(
        StoredConditionTerm::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(derived.append_inputs_from(&child));
    assert!(!derived.knows_bool_value(
        StoredConditionTerm::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(!base.knows_bool_value(
        StoredConditionTerm::signed_less_than(var(40), var(43)).producer_view(),
        false
    ));
    assert!(derived.knows_bool_value(
        StoredConditionTerm::signed_less_than(var(42), var(41)).producer_view(),
        true
    ));
    assert!(!base.knows_bool_value(
        StoredConditionTerm::signed_less_than(var(42), var(41)).producer_view(),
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
            vec![PureFunctionArgument::Value(ProgramValue::Pointer(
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
    let source = StoredConditionTerm::signed_add_overflows(var(60000), var(60001));
    let target = StoredConditionTerm::signed_add_overflows(var(60002), var(60003));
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
                    StoredConditionTerm::signed_add_overflows(var(60003), var(60002))
                        .producer_view()
                ),
                Some(truth)
            );
            assert!(facts.contains_known(&Proposition::condition_is(target.clone(), truth)));
            assert!(!facts.contains_known(&Proposition::condition_is(target.clone(), !truth)));
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::signed_subtract_overflows(var(60002), var(60003))
                        .producer_view()
                ),
                None
            );
            assert_eq!(
                facts.decide_boolean_operand(
                    StoredConditionTerm::int64_signed_add_overflows(var(60002), var(60003))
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
        StoredConditionTerm::signed_add_overflows(var(60100), var(60101)),
        false,
    );
    let target = StoredConditionTerm::signed_add_overflows(var(60102), var(60101));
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
    let total = OldMachineTerm::var(Variable(2));
    let remaining = OldMachineTerm::var(Variable(1_000_002));
    let after = OldMachineTerm::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Subtract,
        left: Box::new(remaining.clone()),
        right: Box::new(OldMachineTerm::uint64_constant(5552)),
    };
    let prefix = |remaining: OldMachineTerm| OldMachineTerm::ClickFunctionApplication {
        name: "prefix".into(),
        arguments: vec![
            PureFunctionArgument::Value(ProgramValue::UInt64(total.clone())),
            PureFunctionArgument::Value(ProgramValue::UInt64(remaining)),
        ],
    };
    let first = prefix(remaining);
    let count = prefix(after.clone());
    let sum = binary_node!(
        Int32,
        Add,
        Box::new(first.clone()),
        Box::new(OldMachineTerm::constant(5552)),
    );
    let difference = OldMachineTerm::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Subtract,
        left: Box::new(total.clone()),
        right: Box::new(after),
    };
    let original = Pointer::new(
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(100_001)), 1),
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
            AddressOffset::scale_int32(first.clone(), 1),
        )));
    let at_sum = original.address().with_offset(AddressOffset::add(
        original.address().offset.clone(),
        AddressOffset::scale_int32(sum.clone(), 1),
    ));
    let at_count = original.address().with_offset(AddressOffset::add(
        original.address().offset.clone(),
        AddressOffset::scale_int32(count.clone(), 1),
    ));
    let target = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            AddressOffset::scale_int64(difference, 1, true),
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
        Proposition::condition_is(StoredConditionTerm::int32_equal(count, sum), true),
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
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(100_001)), 1),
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
    let first = OldMachineTerm::var(Variable(10));
    let second = OldMachineTerm::var(Variable(11));
    let at_first = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            AddressOffset::scale_int64(first.clone(), 1, true),
        )));
    let at_second =
        batch
            .clone()
            .with_address(batch.address().with_offset(AddressOffset::scale_int64(
                second.clone(),
                1,
                true,
            )));
    let sequential = original.address().with_offset(AddressOffset::add(
        at_first.address().offset.clone(),
        AddressOffset::scale_int64(second.clone(), 1, true),
    ));
    let target = original
        .clone()
        .with_address(original.address().with_offset(AddressOffset::add(
            original.address().offset.clone(),
            AddressOffset::scale_int64(
                OldMachineTerm::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Add,
                    left: Box::new(first),
                    right: Box::new(second),
                },
                1,
                true,
            ),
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
fn named_pointer_read_definitions_follow_later_observations() {
    let _session = crate::kernel::VerificationSession::enter();
    let name = |memory: &SharedMemory, cell: &Address| {
        Address::loaded_value(
            &crate::kernel::memory_history::canonical_value_load_memory(memory, cell, 8),
            cell,
        )
    };
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let unrelated = Address::new(AddressBase::Heap(985_003), AddressOffset::constant(0));
    let first = crate::kernel::intern_memory(
        SymbolicMemory::new().store(unrelated.clone(), ProgramValue::UInt32(1u32.into())),
    );
    let named = name(&first, &cell);
    let context = PureFactContext::new();
    assert!(context.pointers_known_equal(&named, &Address::loaded_value(&first, &cell)));
    let later = crate::kernel::intern_memory(
        first
            .memory()
            .clone()
            .store(unrelated, ProgramValue::UInt32(2u32.into())),
    );
    let later_read = Address::loaded_value(&later, &cell);
    // Register both endpoints before their structural equation arrives.
    // Refresh must work even when neither query endpoint is a new graph term.
    let _ = context.equality_graph.address_class(&later_read);
    assert_eq!(named, name(&later, &cell));
    assert!(PureFactContext::new().pointers_known_equal(&named, &later_read));
    assert!(
        crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
            &named,
            &later_read,
            &context
        )
    );
    assert!(context.pointers_known_equal(&named, &later_read));
    assert!(
        PureFactContext::new().pointers_known_equal(&named, &Address::loaded_value(&first, &cell))
    );
}

#[test]
fn structural_pointer_read_definitions_keep_domains_and_reject_partial_writes() {
    let _session = VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let memory = intern_memory(SymbolicMemory::new().store(
        Address::new(AddressBase::Heap(986_005), AddressOffset::constant(0)),
        ProgramValue::UInt32(1u32.into()),
    ));
    let named_memory =
        crate::kernel::memory_history::canonical_value_load_memory(&memory, &cell, 8);
    let named = Pointer::new(
        Address::loaded_value(&named_memory, &cell),
        ProgramType::Int32Pointer,
    );
    let original = Pointer::new(
        Address::loaded_value(&memory, &cell),
        ProgramType::Int32Pointer,
    );
    let context = PureFactContext::new();
    assert!(context.equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&named.clone(), &original),
        true,
    ));
    let changed = intern_memory(
        memory
            .memory()
            .clone()
            .store(cell.offset_by_bytes(4), ProgramValue::UInt32(9u32.into())),
    );
    let changed_memory =
        crate::kernel::memory_history::canonical_value_load_memory(&changed, &cell, 8);
    let changed = Pointer::new(
        Address::loaded_value(&changed_memory, &cell),
        ProgramType::Int32Pointer,
    );
    assert!(!context.equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&named, &changed),
        true,
    ));
}

#[test]
fn stored_pointer_read_definitions_preserve_bounds_and_reject_partial_overwrites() {
    let _session = VerificationSession::enter();
    let slot = Address::symbolic(Variable(987_001));
    let target = Address::symbolic(Variable(987_002));
    let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
        .with_bounds(Some(SubobjectBounds::new(target.clone(), 4u32.into())));
    let memory = intern_memory(
        SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone())),
    );
    let read = Pointer::new(
        Address::loaded_value(&memory, &slot),
        ProgramType::Int32Pointer,
    );
    assert_ne!(read, stored);
    let facts = PureFactContext::new();
    assert!(facts.equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&read.clone(), &stored.clone()),
        true
    ));
    let larger = stored
        .clone()
        .with_bounds(Some(SubobjectBounds::new(target, 8u32.into())));
    assert!(!facts.equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&read, &larger),
        true
    ));
    let changed = intern_memory(
        memory
            .memory()
            .clone()
            .store(slot.offset_by_bytes(4), ProgramValue::UInt32(9u32.into())),
    );
    let changed_read = Pointer::new(
        Address::loaded_value(&changed, &slot),
        ProgramType::Int32Pointer,
    );
    assert!(!facts.equality_graph.knows_condition(
        &StoredConditionTerm::written_pointer_equal(&changed_read, &stored),
        true
    ));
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
    let written = MemoryRange::new(other, 0u32.into(), 2u32.into());
    let separated = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(written.clone())),
        right: Box::new(Resource::Memory(MemoryRange::new(
            slot.clone(),
            0u32.into(),
            2u32.into(),
        ))),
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
fn pointer_domain_queries_register_stored_read_definitions_without_prior_address_queries() {
    let _session = VerificationSession::enter();
    let slot = Address::symbolic(Variable(989_100));
    let target = Address::symbolic(Variable(989_101));
    let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer);
    let memory = intern_memory(
        SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone())),
    );
    let read = Address::loaded_value(&memory, &slot);
    let root = Address::new(AddressBase::Heap(989_102), AddressOffset::constant(0));
    let root_memory = intern_memory(SymbolicMemory::new().store(
        slot.clone(),
        ProgramValue::typed_pointer(root, ProgramType::Int32Pointer),
    ));
    let root_read = Address::loaded_value(&root_memory, &slot);
    // Each query starts with a cold graph. A preceding numeric/full-pointer
    // equality query must not be needed to make its domain definition visible.
    assert_eq!(
        [
            EqualityGraph::default().provenance_equal(&read, stored.provenance()),
            EqualityGraph::default().bounds_owners_equal(&read, stored.bounds_owner().unwrap()),
            EqualityGraph::default().bounds_owner_is_root(&root_read),
        ],
        [true, true, true]
    );
    let partial = intern_memory(
        memory
            .memory()
            .clone()
            .store(slot.offset_by_bytes(4), ProgramValue::UInt32(0u32.into())),
    );
    let partial_read = Address::loaded_value(&partial, &slot);
    assert!(!EqualityGraph::default().provenance_equal(&partial_read, stored.provenance()));
    assert!(
        !EqualityGraph::default()
            .bounds_owners_equal(&partial_read, stored.bounds_owner().unwrap())
    );
    assert!(!EqualityGraph::default().bounds_owner_is_root(&partial_read));
}

#[test]
fn native_and_shared_word_arguments_have_the_same_typed_call_congruence() {
    let _session = VerificationSession::enter();
    let word = OldMachineTerm::add(var(998_730), OldMachineTerm::constant(3));
    let root = crate::kernel::KernelTermImport::default()
        .machine(crate::kernel::MachineIntegerType::Int32, &word);
    let shared = PureFunctionArgument::SharedMachine(
        crate::kernel::SharedMachineIntegerTerm::from_shared(
            crate::kernel::MachineIntegerType::Int32,
            root.clone(),
        )
        .unwrap(),
    );
    let native = scalar(word);
    assert_eq!(native.machine_identity(), shared.machine_identity());
    let native_application =
        crate::kernel::SharedPureApplication::intern("typed_call".into(), vec![native.clone()]);
    let shared_application =
        crate::kernel::SharedPureApplication::intern("typed_call".into(), vec![shared.clone()]);
    assert_eq!(native_application, shared_application);
    assert!(matches!(
        native_application.arguments()[0],
        PureFunctionArgument::Value(_)
    ));
    assert!(matches!(
        shared_application.arguments()[0],
        PureFunctionArgument::SharedMachine(_)
    ));
    let held = eq(call("typed_call", vec![native]), var(998_731));
    let context = PureFactContext::new().assume_proposition(held);
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(context.contains_known(&eq(call("typed_call", vec![shared]), var(998_731))));
    let unsigned = PureFunctionArgument::SharedMachine(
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
