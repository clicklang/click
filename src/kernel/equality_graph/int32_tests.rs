use super::*;
use crate::kernel::MachineOperandView as V;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms::{
    binary_root, folded_add, int32_literal, int32_value, int32_var, read_word, retained_uint32,
    root_condition, scale_int32_root, scaled_int32_root, uint32_literal,
};

fn var(id: u64) -> KernelTerm {
    int32_var(Variable(id))
}

fn eq(left: &KernelTerm, right: &KernelTerm) -> crate::kernel::StoredConditionTerm {
    root_condition::int32_equal(left.clone(), right.clone())
}

/// The `uint8` conversion of an `int32` value, as `machine_integer_cast`
/// builds it.
fn byte_of(value: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineIntegerType as T;
    value
        .with_machine_observation_type(T::Int32)
        .checking_machine_cast(T::Int32, T::UInt8)
}

/// The resolved value of a load, if any, is `expected`; `None` expects no
/// resolution.
fn resolves_to(
    context: &PureFactContext,
    load: &KernelTerm,
    expected: Option<&KernelTerm>,
) -> bool {
    use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey;
    let resolved = context.resolve_memory_load_operand(V::Shared(load));
    match (resolved, expected) {
        (None, None) => true,
        (Some(resolved), Some(expected)) => {
            let crate::kernel::KernelType::Program(ty) = expected.ty() else {
                panic!("a machine-integer expectation")
            };
            let format = MachineIntegerType::from_program_type(*ty).expect("a machine integer");
            ScalarOperandKey::for_format(format, resolved.operand())
                == ScalarOperandKey::for_format(format, V::Shared(expected))
        }
        _ => false,
    }
}

/// Whether a load resolves to some value.
fn resolves(context: &PureFactContext, load: &KernelTerm) -> bool {
    context
        .resolve_memory_load_operand(V::Shared(load))
        .is_some()
}

/// Whether two sums are proven equal addend by addend.
fn add_terms_equal(context: &PureFactContext, left: &KernelTerm, right: &KernelTerm) -> bool {
    context.bitvector_add_terms_proven_equal(left, right)
}

fn unsigned_composition(value: KernelTerm) -> KernelTerm {
    binary_root!(
        Int32,
        BitwiseXor,
        binary_root!(UInt32, Remainder, value.clone(), var(90_001),),
        binary_root!(UInt32, Divide, value, var(90_002),),
    )
}

#[test]
fn unsigned_congruence_propagates_late_aliases_without_injectivity_or_signed_coercion() {
    let (a, b) = (var(90_003), var(90_004));
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(
        &unsigned_composition(a.clone()),
        &unsigned_composition(b.clone())
    ));
    let parent = graph.clone();
    graph.add_int32_equality(&a, &b);
    assert!(graph.are_int32_equal(
        &unsigned_composition(a.clone()),
        &unsigned_composition(b.clone())
    ));
    let sibling = parent;
    assert!(!sibling.are_int32_equal(
        &unsigned_composition(a.clone()),
        &unsigned_composition(b.clone())
    ));
    let unsigned = binary_root!(UInt32, Remainder, a.clone(), var(90_001));
    let signed = binary_root!(Int32, Remainder, b.clone(), var(90_001));
    let quotient = binary_root!(UInt32, Divide, b.clone(), var(90_001));
    assert!(!graph.are_int32_equal(&unsigned, &signed));
    assert!(!graph.are_int32_equal(&unsigned, &quotient));
    let mut results_only = EqualityGraph::default();
    results_only.add_int32_equality(
        &unsigned_composition(a.clone()),
        &unsigned_composition(b.clone()),
    );
    assert!(!results_only.are_int32_equal(&a, &b));
    let undefined = binary_root!(UInt32, Divide, a, int32_literal(0));
    assert!(!graph.are_int32_equal(&undefined, &int32_literal(0)));
}

#[test]
fn unsigned_congruence_keeps_load_states_and_widths_distinct() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("unsigned", 4));
    let pointer = Address::new("unsigned".into(), AddressOffset::constant(0));
    let after = intern_memory(before.memory().clone().store(
        pointer.clone(),
        ProgramValue::UInt32(retained_uint32(uint32_literal(9))),
    ));
    let load = |memory, kind| read_word(memory, Box::new(pointer.clone()), kind);
    let old = load(ProgramPoint::at(&before), LoadKind::Int32);
    let value = var(90_012);
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&old, &value);
    assert!(graph.are_int32_equal(
        &unsigned_composition(old),
        &unsigned_composition(value.clone())
    ));
    assert!(!graph.are_int32_equal(
        &unsigned_composition(load(ProgramPoint::at(&after), LoadKind::Int32)),
        &unsigned_composition(value.clone())
    ));
    assert!(!graph.are_int32_equal(
        &unsigned_composition(load(ProgramPoint::at(&before), LoadKind::UInt16)),
        &unsigned_composition(value)
    ));
}

#[test]
fn int32_equality_is_transitive_symmetric_and_branch_local() {
    let (a, b, c) = (var(1), var(2), var(3));
    let mut parent = EqualityGraph::default();
    parent.add_int32_equality(&a, &b);
    let sibling = parent.clone();
    let mut branch = parent.clone();
    assert!(!branch.are_int32_equal(&a, &c));
    branch.add_int32_equality(&b, &c);
    assert!(branch.are_int32_equal(&c, &a));
    assert!(branch.are_int32_equal(&a, &a));
    assert!(!parent.are_int32_equal(&a, &c));
    assert!(!sibling.are_int32_equal(&a, &c));
    assert!(!branch.add_int32_equality(&c, &a));
}

#[test]
fn shallow_scalar_decision_uses_graph_congruence_and_keeps_branch_scope() {
    let (a, b) = (var(1), var(2));
    let plus_one = |value| binary_root!(Int32, Add, value, int32_literal(1));
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    assert_eq!(
        branch.decide_bitvector_equality_shallow_views(
            V::Shared(&plus_one(a.clone())),
            V::Shared(&plus_one(b.clone()))
        ),
        Some(true)
    );
    assert_eq!(
        branch
            .decide_boolean_operand(eq(&plus_one(a.clone()), &plus_one(b.clone())).producer_view()),
        Some(true)
    );
    assert_ne!(
        parent.decide_bitvector_equality_shallow_views(
            V::Shared(&plus_one(a.clone())),
            V::Shared(&plus_one(b.clone()))
        ),
        Some(true)
    );
    assert_ne!(
        parent
            .decide_boolean_operand(eq(&plus_one(a.clone()), &plus_one(b.clone())).producer_view()),
        Some(true)
    );
}

#[test]
fn fact_transport_uses_graph_int32_congruence_without_the_legacy_index() {
    let (a, b, limit) = (var(1), var(2), var(3));
    let sum = |value| folded_add(value, int32_literal(1));
    let source = root_condition::signed_less_than(sum(a.clone()), limit.clone());
    let target = root_condition::signed_less_than(sum(b.clone()), limit);
    let premise = eq(&a, &b);
    let parent = PureFactContext::new().assume_condition_field(source.clone(), true);
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(branch.stored_condition_matches(&source, target.producer_view()));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!parent.stored_condition_matches(&source, target.producer_view()));
}

#[test]
fn fact_transport_uses_registered_load_congruence_only_in_one_state() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("int32", 16));
    let pointer = |index| Address::new("int32".into(), scale_int32_root(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (var(11), var(12));
    let after = intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let left = load(&before, a.clone());
    let right = load(&before, b.clone());
    let later = load(&after, b.clone());
    let fact = root_condition::signed_less_than(left, int32_literal(20));
    let target = root_condition::signed_less_than(right, int32_literal(20));
    let later_target = root_condition::signed_less_than(later, int32_literal(20));
    let context = PureFactContext::new().assume_condition_field(eq(&a, &b), true);
    assert!(context.stored_condition_matches(&fact, target.producer_view()));
    assert!(!context.stored_condition_matches(&fact, later_target.producer_view()));
}

#[test]
fn resolved_four_byte_load_uses_graph_value_equality_but_keeps_state_scope() {
    let _session = VerificationSession::enter();
    let pointer = Address::new("resolved-int32".into(), AddressOffset::constant(0));
    let (a, b) = (var(31), var(32));
    let sum = |value| folded_add(value, int32_literal(1));
    // A stored byte is a canonical `uint8` carrier: the conversion of the sum.
    let byte = |value| byte_of(value);
    let before = intern_memory(
        SymbolicMemory::new()
            .with_block("resolved-int32", 4)
            .store(pointer.clone(), int32_value(sum(a.clone()))),
    );
    let after = intern_memory(before.memory().clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let byte_memory = intern_memory(SymbolicMemory::new().with_block("resolved-int32", 1).store(
        pointer.clone(),
        ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_exact_root(&byte(sum(a.clone()))).unwrap(),
        ),
    ));
    let load = |memory: &SharedMemory| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let old_load = load(&before);
    let new_load = load(&after);
    let byte_load = int32_var(load_variable_for_cell_with_origin(
        &crate::kernel::ProgramPoint::starting_at(byte_memory.memory()),
        &pointer,
        crate::kernel::LoadKind::UInt8,
        1,
        &crate::kernel::ProgramPoint::starting_at(byte_memory.memory()),
    ));
    let target = sum(b.clone());
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    assert!(resolves_to(&branch, &old_load, Some(&sum(a.clone()))));
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(branch.memory_load_operands_proven_equal(V::Shared(&old_load), V::Shared(&target)));
    assert!(branch.memory_load_operands_proven_equal(V::Shared(&target), V::Shared(&old_load)));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!branch.memory_load_operands_proven_equal(V::Shared(&new_load), V::Shared(&target)));
    assert!(resolves_to(&branch, &byte_load, Some(&byte(sum(a)))));
    assert!(!branch.memory_load_operands_proven_equal(V::Shared(&byte_load), V::Shared(&target)));
    assert!(!parent.memory_load_operands_proven_equal(V::Shared(&old_load), V::Shared(&target)));
}

#[test]
fn two_resolved_four_byte_loads_compare_values_with_state_scope() {
    let _session = VerificationSession::enter();
    let pointer =
        |offset| Address::new("two-resolved-int32".into(), AddressOffset::constant(offset));
    let (a, b) = (var(41), var(42));
    let sum = |value| folded_add(value, int32_literal(1));
    // A stored byte is a canonical `uint8` carrier: the conversion of the sum.
    let byte = |value| byte_of(value);
    let left_pointer = pointer(0);
    let right_pointer = pointer(4);
    let before = intern_memory(
        SymbolicMemory::new()
            .with_block("two-resolved-int32", 8)
            .store(left_pointer.clone(), int32_value(sum(a.clone())))
            .store(right_pointer.clone(), int32_value(sum(b.clone()))),
    );
    let after = intern_memory(before.memory().clone().store(
        right_pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let byte_memory = intern_memory(
        SymbolicMemory::new()
            .with_block("two-resolved-int32", 8)
            .store(
                right_pointer.clone(),
                ProgramValue::UInt8(
                    crate::kernel::RetainedUInt8::from_exact_root(&byte(sum(b.clone()))).unwrap(),
                ),
            ),
    );
    let load = |memory: &SharedMemory, pointer: &Address, width| {
        let kind = if width == 1 {
            crate::kernel::LoadKind::UInt8
        } else {
            crate::kernel::LoadKind::Int32
        };
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            pointer,
            kind,
            width,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let left = load(&before, &left_pointer, 4);
    let right = load(&before, &right_pointer, 4);
    let overwritten = load(&after, &right_pointer, 4);
    let byte_load = load(&byte_memory, &right_pointer, 1);
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    assert!(resolves_to(&branch, &left, Some(&sum(a))));
    assert!(resolves_to(&branch, &right, Some(&sum(b))));
    assert!(resolves(&branch, &byte_load));
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(branch.memory_load_operands_proven_equal(V::Shared(&left), V::Shared(&right)));
    assert!(branch.memory_load_operands_proven_equal(V::Shared(&right), V::Shared(&left)));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!branch.memory_load_operands_proven_equal(V::Shared(&left), V::Shared(&overwritten)));
    assert!(!branch.memory_load_operands_proven_equal(V::Shared(&left), V::Shared(&byte_load)));
    assert!(!parent.memory_load_operands_proven_equal(V::Shared(&left), V::Shared(&right)));
}

#[test]
fn direct_composite_int32_argument_uses_graph_with_state_scope() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("resource-value", 8));
    let pointer = |index| Address::new("resource-value".into(), scale_int32_root(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (var(51), var(52));
    let after = intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let resource = |value| Resource::Composite {
        name: "indexed-value".into(),
        arguments: vec![int32_value(value).into()].into(),
    };
    let left = resource(load(&before, a.clone()));
    let right = resource(load(&before, b.clone()));
    let later = resource(load(&after, b.clone()));
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(crate::kernel::memory_history::resources_directly_match(
        &left, &right, &branch,
    ));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!crate::kernel::memory_history::resources_directly_match(
        &left, &later, &branch,
    ));
    assert!(!crate::kernel::memory_history::resources_directly_match(
        &left, &right, &parent,
    ));
}

#[test]
fn resource_instance_int32_field_uses_graph_with_state_scope() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("instance-value", 8));
    let pointer = |index| Address::new("instance-value".into(), scale_int32_root(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (var(61), var(62));
    let after = intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let schema = ResourceFieldSchema::new(vec![(
        "value".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let instance = |value| {
        Resource::Instance(
            ResourceInstance::new(
                InstanceId::from_variable(Variable(6100)),
                "instance-value".into(),
                vec![crate::kernel::test_terms::int32_literal_value(3).into()].into(),
                schema.clone(),
                vec![int32_value(value).into()].into(),
            )
            .unwrap(),
        )
    };
    let left = instance(load(&before, a.clone()));
    let right = instance(load(&before, b.clone()));
    let later = instance(load(&after, b.clone()));
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(crate::kernel::memory_history::resources_directly_match(
        &left, &right, &branch,
    ));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!crate::kernel::memory_history::resources_directly_match(
        &left, &later, &branch,
    ));
    assert!(!crate::kernel::memory_history::resources_directly_match(
        &left, &right, &parent,
    ));
}

#[test]
fn certification_uses_graph_int32_equality_with_state_scope() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("certified-int32", 8));
    let pointer = |index| Address::new("certified-int32".into(), scale_int32_root(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (var(81), var(82));
    let after = intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let sum = |value| folded_add(value, int32_literal(1));
    let left = sum(load(&before, a.clone()));
    let right = sum(load(&before, b.clone()));
    let later = sum(load(&after, b.clone()));
    let goal = |right| Proposition::condition_is(eq(&left, &right), true);
    let certifies = |context: &PureFactContext, goal: &Proposition| {
        crate::kernel::PureFactContext::settles_exactly(context, goal)
    };
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    let _scope = branch.enter_id_scope();
    PureFactContext::reset_bitvector_equality_index_fact_visits();
    assert!(certifies(&branch, &goal(right.clone())));
    assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
    assert!(!certifies(&branch, &goal(later)));
    assert!(!certifies(&parent, &goal(right.clone())));
}

#[test]
fn reordered_sum_matches_graph_equal_load_addends_in_one_state() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("int32", 16));
    let pointer = |index| Address::new("int32".into(), scale_int32_root(index, 4));
    let load = |memory: &SharedMemory, index| {
        int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &pointer(index),
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let (a, b) = (var(21), var(22));
    let after = intern_memory(before.memory().clone().store(
        pointer(b.clone()),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let sum = |value, other| folded_add(value, other);
    let fixed = var(23);
    let left = sum(load(&before, a.clone()), fixed.clone());
    let right = sum(fixed.clone(), load(&before, b.clone()));
    let later = sum(fixed, load(&after, b.clone()));
    let premise = eq(&a, &b);
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_condition_field(premise.clone(), true);
    assert!(!branch.equality_graph.are_int32_equal(&left, &right));
    assert!(add_terms_equal(&branch, &left, &right));
    assert_eq!(
        branch.decide_boolean_operand(eq(&left, &right).producer_view()),
        Some(true)
    );
    assert!(!add_terms_equal(&branch, &left, &later));
    assert!(!add_terms_equal(&parent, &left, &right));
}

#[test]
fn int32_classes_are_typed_and_integer_operators_have_congruence() {
    let (a, b) = (var(1), var(2));
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&a, &b);
    assert!(!graph.are_offsets_equal(
        &(AddressOffset::variable(Variable(1))).clone(),
        &(AddressOffset::variable(Variable(2))).clone(),
    ));
    assert!(!graph.are_equal(
        &Address::symbolic(Variable(1)),
        &Address::symbolic(Variable(2))
    ));
    assert!(graph.are_offsets_equal(
        &(scale_int32_root(a.clone(), 4)).clone(),
        &(scale_int32_root(b.clone(), 4)).clone(),
    ));
    let plus_one = |value| binary_root!(Int32, Add, value, int32_literal(1));
    assert!(graph.are_int32_equal(&plus_one(a.clone()), &plus_one(b.clone())));
    let minus_one = |value| binary_root!(Int32, Subtract, value, int32_literal(1));
    assert!(graph.are_int32_equal(&minus_one(a.clone()), &minus_one(b.clone())));
    assert!(!graph.are_int32_equal(&plus_one(a), &minus_one(b)));
    graph.add_offset_equality(
        &(AddressOffset::variable(Variable(3))).clone(),
        &(AddressOffset::variable(Variable(4))).clone(),
    );
    assert!(!graph.are_int32_equal(&var(3), &var(4)));
    assert!(!graph.are_int32_equal(&int32_literal(0), &int32_literal(1)));
}

#[test]
fn int32_restriction_and_contradiction_preserve_support() {
    let (a, b, c) = (var(10), var(11), var(12));
    let ab = eq(&a, &b);
    let bc = eq(&b, &c);
    let offset = |i| AddressOffset::variable(Variable(i));
    let pq = StoredConditionTerm::address_equal(
        &Address::symbolic(Variable(20)),
        &Address::symbolic(Variable(21)),
    );
    let xy = StoredConditionTerm::address_offset_equal(&offset(30), &offset(31));
    let context = PureFactContext::new()
        .assume_condition_field(ab.clone(), true)
        .assume_condition_field(bc.clone(), true)
        .assume_condition_field(pq.clone(), true)
        .assume_condition_field(xy.clone(), true);
    assert!(context.equality_graph.are_int32_equal(&a, &c));
    let restricted = context.restricted_to_stored_facts(&[(ab, true)], &[]);
    assert!(restricted.equality_graph.are_int32_equal(&a, &b));
    assert!(!restricted.equality_graph.are_int32_equal(&a, &c));
    let replaced = context.clone().assume_condition_field(bc, false);
    assert!(replaced.is_inconsistent());
    assert!(replaced.equality_graph.are_int32_equal(&a, &c));
    assert!(context.equality_graph.are_int32_equal(&a, &c));
}

#[test]
fn int32_load_identity_keeps_states_separate() {
    let _session = VerificationSession::enter();
    let before = intern_memory(SymbolicMemory::new().with_block("int32", 8));
    let pointer = Address::symbolic(Variable(40));
    let after = intern_memory(before.memory().clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(9),
    ));
    let load = |memory: &SharedMemory| {
        read_word(
            ProgramPoint::at(memory),
            Box::new(pointer.clone()),
            crate::kernel::LoadKind::Int32,
        )
    };
    let named = int32_var(load_variable_for_cell_with_origin(
        &crate::kernel::ProgramPoint::starting_at(before.memory()),
        &pointer,
        crate::kernel::LoadKind::Int32,
        4,
        &crate::kernel::ProgramPoint::starting_at(before.memory()),
    ));
    let a = var(41);
    let context = PureFactContext::new()
        .assume_condition_field(eq(&load(&before), &a), true)
        .assume_condition_field(eq(&named, &a), true);
    assert!(context.equality_graph.are_int32_equal(&load(&before), &a));
    assert!(!context.equality_graph.are_int32_equal(&load(&after), &a));
    let scale = |value| scale_int32_root(value, 4);
    assert!(
        context
            .equality_graph
            .are_offsets_equal(&(scale(load(&before))).clone(), &(scale(a.clone())).clone())
    );
    assert!(
        !context
            .equality_graph
            .are_offsets_equal(&(scale(load(&after))).clone(), &(scale(a.clone())).clone())
    );
    let sum = |value| binary_root!(Int32, Add, value, var(42));
    assert!(
        context
            .equality_graph
            .are_int32_equal(&sum(load(&before)), &sum(a.clone()))
    );
    assert!(
        !context
            .equality_graph
            .are_int32_equal(&sum(load(&after)), &sum(a.clone()))
    );
}

#[test]
fn offset_premises_support_scalar_graph_edges() {
    let (a, b, c) = (var(70), var(71), var(72));
    let offset_eq = |left: KernelTerm, right: KernelTerm| {
        StoredConditionTerm::address_offset_equal(
            &scale_int32_root(left, 4),
            &scale_int32_root(right, 4),
        )
    };
    let scaled = offset_eq(a.clone(), b.clone());
    let direct = eq(&a, &b);
    let bc = eq(&b, &c);
    let context = PureFactContext::new()
        .assume_condition_field(scaled.clone(), true)
        .assume_condition_field(direct.clone(), true)
        .assume_condition_field(bc.clone(), true);
    assert!(context.equality_graph.are_int32_equal(&a, &c));
    let restricted = context.restricted_to_stored_facts(&[(scaled, true)], &[]);
    assert!(restricted.equality_graph.are_int32_equal(&a, &b));
    assert!(!restricted.equality_graph.are_int32_equal(&a, &c));
    let mut context = PureFactContext::new();
    for width in [0, 1, 8] {
        context = context.assume_condition_field(
            StoredConditionTerm::address_offset_equal(
                &scaled_int32_root(a.clone(), width),
                &scaled_int32_root(b.clone(), width),
            ),
            true,
        );
    }
    assert!(
        !context.equality_graph.are_int32_equal(&a, &b),
        "this ingress only translates four-byte element-index premises"
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/int32_tests.rs");
}

#[test]
fn parameter_shortcuts_notice_byte_coordinates_inside_an_alias_expression() {
    let _session = VerificationSession::enter();
    let offset = |i: u64| AddressOffset::variable(Variable(995_000 + i));
    let input = StoredConditionTerm::written_offset_equal(
        &AddressOffset::raw_add(offset(0), offset(1)),
        &offset(2),
    );
    let facts = PureFactContext::new().assume_condition(input.clone(), true);
    assert!(
        facts
            .equality_graph
            .offset_has_source_dependencies(&offset(1).clone())
    );
    assert!(
        !facts
            .equality_graph
            .offset_has_source_dependencies(&offset(3).clone())
    );
}

#[test]
fn complete_pointer_equalities_supply_only_their_true_numeric_consequences() {
    let _session = VerificationSession::enter();
    let pointer = |id| {
        Pointer::new(
            Address::new(AddressBase::ExternalArgument, scale_int32_root(var(id), 4)),
            ProgramType::Int32Pointer,
        )
    };
    let (left, right) = (pointer(941_001), pointer(941_002));
    let equality = StoredConditionTerm::reduced_pointer_equal(&left, &right);
    assert!(equality.pointer_offset_sides().is_none());
    let mut graph = EqualityGraph::default();

    assert!(!graph.add_condition(&equality, true));
    assert!(graph.add_condition(&equality, false));

    let context = PureFactContext::new().assume_condition_field(equality.clone(), true);
    assert!(
        context
            .recorded_equality_class_view(V::Shared(&var(941_001)))
            .iter()
            .any(|member| member.operand_view().variable() == Some(&Variable(941_002)))
    );
    assert!(
        context
            .equality_graph
            .offset_has_source_dependencies(&left.offset)
    );
    let negative = PureFactContext::new().assume_condition_field(equality, false);
    assert!(
        !negative
            .recorded_equality_class_view(V::Shared(&var(941_001)))
            .iter()
            .any(|member| member.operand_view().variable() == Some(&Variable(941_002)))
    );
    let numeric =
        PureFactContext::new().assume_condition_field(eq(&var(941_001), &var(941_002)), true);
    assert!(!numeric.pointer_provenance_match(&left, &right));
}

#[test]
fn recorded_shared_index_members_keep_source_order_without_exporting() {
    use crate::kernel::{
        KernelTermExport, MachineBinaryOp as O, MachineIntegerType as T,
        SharedMachineIntegerTerm as S,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let x = var(1081701);
    let y = var(1081702);
    let shared = |root: &KernelTerm| {
        let root = root.clone();
        S::from_shared(
            T::Int32,
            KernelTerm::machine_binary_shared(T::Int32, O::Add, [root.clone(), root]),
        )
        .unwrap()
    };
    let left = shared(&x);
    let right = shared(&y);
    let equality = StoredConditionTerm::written_offset_equal(
        &AddressOffset::int32_scaled(left.clone(), 4),
        &AddressOffset::int32_scaled(right.clone(), 4),
    );
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_condition(equality.clone(), true);
    let exports = KernelTermExport::machine_export_count();
    let members = facts.recorded_equality_class_view(left.operand_view());
    assert!(members.iter().any(|member| {
        crate::kernel::machine_operand_syntax_cmp(member.operand_view(), right.operand_view())
            .is_eq()
    }));
    assert!(
        empty
            .recorded_equality_class_view(left.operand_view())
            .is_empty()
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn scalar_query_misses_leave_the_graph_empty_and_follow_later_equalities() {
    let _session = VerificationSession::enter();
    let mut graph = EqualityGraph::default();
    let count = |graph: &EqualityGraph| graph.state.lock().unwrap().terms.node_count();
    let x = var(784521);
    let y = var(784522);
    let value = uint32_literal(u32::MAX);
    let difference = binary_root!(Int32, Subtract, x.clone(), y.clone());
    let before = count(&graph);
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    assert!(!graph.are_int32_equal(&x, &y));
    assert!(!graph.are_int32_equal(&x, &value));
    assert!(
        graph
            .scalar_normalization_class_view(V::Shared(&x))
            .is_none()
    );
    assert_eq!(graph.signed_int32_interval(&x), None);
    assert_eq!(graph.signed_int32_interval(&difference), None);
    assert_eq!(count(&graph), before);

    assert!(graph.add_int32_equality(&x, &y));
    assert!(graph.add_int32_equality(&y, &value));
    assert!(graph.are_int32_equal(&x, &int32_literal(u32::MAX)));
    assert!(matches!(
        graph.scalar_normalization_class_view(V::Shared(&x)),
        Some((
            _,
            crate::kernel::assumptions::SignedConstantResolution::Known(-1)
        ))
    ));
    for root in [&x, &y, &value, &difference] {
        assert!(!root.has_cached_machine_leaf());
    }
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}
