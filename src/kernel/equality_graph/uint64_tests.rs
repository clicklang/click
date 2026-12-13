use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms::{
    binary_root, int32_literal, int32_var, integer_address, integer_to_machine, machine_variable,
    numeric_address, read_root, root_condition, shared_machine, uint64_literal, uint64_value,
    uint64_var, word_call,
};

fn word(memory: &SharedMemory, pointer: &Address, bytes: u32) -> KernelTerm {
    uint64_var(crate::kernel::eval::load_variable_for_exact_cell(
        &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        pointer,
        LoadKind::Bits64,
        bytes,
    ))
}
fn packed(value: &KernelTerm, parent: &Address) -> KernelTerm {
    binary_root!(
        UInt64,
        Add,
        numeric_address(parent, crate::kernel::AddressObjectClass::NONE),
        binary_root!(UInt64, BitwiseAnd, value.clone(), uint64_literal(1)),
    )
}
fn fact(a: KernelTerm, b: KernelTerm) -> Proposition {
    Proposition::condition_is(root_condition::uint64_equal(a, b), true)
}
fn alias(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
        true,
    )
}

fn raw_address(pointer: &Address) -> KernelTerm {
    // Deliberately bypass the surface constructor's address cancellation.
    numeric_address(pointer, AddressObjectClass::NONE)
}

#[test]
fn integer_address_coordinates_join_word_classes_and_follow_scoped_equalities() {
    let _session = VerificationSession::enter();
    let bits = uint64_var(Variable(960_001));
    let pointer = Address::symbolic(Variable(960_002));
    let decoded = Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&bits))
        .expect("numeric test address");
    let equation = fact(bits.clone(), raw_address(&pointer));
    let goal = Proposition::condition_is(
        root_condition::uint64_equal(raw_address(&decoded), raw_address(&pointer)),
        true,
    );
    let base = PureFactContext::new();
    // Register the constructor before the premise, exercising a late merge.
    assert!(
        base.equality_graph
            .are_uint64_equal(&raw_address(&decoded), &bits)
    );
    assert!(!base.contains_known(&goal));
    let child = base.clone().assume_proposition(equation.clone());
    assert!(child.contains_known(&goal));
    assert!(
        child
            .equality_graph
            .are_uint64_equal(&raw_address(&decoded), &raw_address(&pointer))
    );
    assert!(!base.contains_known(&goal));
    assert!(!child.restricted_to_facts(&[], &[]).contains_known(&goal));
    let left = Pointer::new(decoded.clone(), ProgramType::Int32Pointer);
    let right = Pointer::new(pointer.clone(), ProgramType::Int32Pointer);
    // A cast that already carries the exact original domain can compare its
    // numeric coordinates. A bare address name cannot manufacture that domain.
    let original_domain = right.clone().with_address(decoded.clone());
    assert!(child.contains_known(&Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(&original_domain.clone(), &right.clone()),
        true,
    )));
    assert!(child.contains_known(&Proposition::condition_is(
        StoredConditionTerm::reduced_pointer_equal(&original_domain, &right.clone()),
        true,
    )));
    assert!(!child.contains_known(&Proposition::condition_is(
        StoredConditionTerm::address_equal(&decoded, &pointer),
        true,
    )));
    assert!(!child.pointer_provenance_match(&left, &right));
    assert!(!child.contains_known(&Proposition::condition_is(
        StoredConditionTerm::reduced_pointer_equal(&left, &right),
        true,
    )));
}

#[test]
fn equal_integer_address_words_do_not_merge_pointer_names_or_domains() {
    let _session = VerificationSession::enter();
    let a = uint64_var(Variable(960_005));
    let b = uint64_var(Variable(960_006));
    let p = Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&a))
        .expect("numeric test address");
    let q = Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&b))
        .expect("numeric test address");
    let mut context = PureFactContext::new();
    assert!(
        !context
            .equality_graph
            .are_uint64_equal(&raw_address(&p), &raw_address(&q))
    );
    context = context.assume_proposition(fact(a, b));
    assert!(
        context
            .equality_graph
            .are_uint64_equal(&raw_address(&p), &raw_address(&q))
    );
    assert!(!context.equality_graph.are_equal(&p, &q));
    let p = Pointer::new(p, ProgramType::Int32Pointer);
    let q = Pointer::new(q, ProgramType::Int32Pointer);
    assert!(!context.pointer_provenance_match(&p, &q));
    assert!(!context.contains_known(&Proposition::condition_is(
        StoredConditionTerm::reduced_pointer_equal(&p, &q),
        true,
    )));
}

#[test]
fn wide_equality_inputs_reconstruct_in_derived_graphs() {
    let _session = VerificationSession::enter();
    let p = Address::symbolic(Variable(930_001));
    let q = Address::symbolic(Variable(930_002));
    let a = uint64_var(Variable(930_003));
    let b = uint64_var(Variable(930_004));
    let mut graph = EqualityGraph::default();
    let mut derived = graph.input_root();
    graph.add_uint64_equality(&a, &packed(&b, &p));
    graph.add_equality(&p, &q);
    assert!(derived.append_inputs_from(&graph));
    assert!(derived.are_uint64_equal(&a, &packed(&b, &q)));
    assert!(!graph.input_root().are_uint64_equal(&a, &packed(&b, &q)));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/uint64_tests.rs");
}

#[test]
fn a_wide_read_requires_an_explicit_store_equation_even_through_aliases() {
    let _session = VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new().with_block("cells", 32));
    let stored_at = Address::new("cells".into(), AddressOffset::constant(8));
    let value = ProgramValue::uint64_literal(5);
    let after = intern_memory(
        memory
            .memory()
            .clone()
            .store(stored_at.clone(), value.clone()),
    );
    let alias_of = Address::symbolic(Variable(960_101));
    let read = word(&after, &alias_of, 8);
    let five = uint64_literal(5);
    let base = PureFactContext::new();
    assert!(!base.equality_graph.are_uint64_equal(&read, &five));
    let aliased = base
        .clone()
        .assume_proposition(alias(&alias_of, &stored_at));
    assert!(
        !aliased.equality_graph.are_uint64_equal(&read, &five),
        "an address equality must not import a cached value"
    );
    let equation =
        crate::kernel::memory_history::store_value_equation(after.memory(), &stored_at, &value)
            .expect("wide store equation");
    let established = aliased.clone().assume_proposition(equation.clone());
    assert!(established.equality_graph.are_uint64_equal(&read, &five));
    assert!(!aliased.equality_graph.are_uint64_equal(&read, &five));
    // Also exercise a read registered before the address equality arrives.
    let mut graph = base.clone().assume_proposition(equation).equality_graph;
    assert!(!graph.are_uint64_equal(&read, &five));
    graph.add_equality(&alias_of, &stored_at);
    assert!(graph.are_uint64_equal(&read, &five));
    assert!(
        !established
            .equality_graph
            .are_uint64_equal(&word(&memory, &alias_of, 8), &five)
    );
}

#[test]
fn raw_wide_read_requires_its_explicit_store_equation() {
    use crate::kernel::MachineOperandView as V;
    let _session = VerificationSession::enter();
    let pointer = Address::new("wide".into(), AddressOffset::constant(0));
    let value = uint64_literal(0xfedc_ba98_7654_3210);
    let stored = uint64_value(value.clone());
    let after = intern_memory(
        SymbolicMemory::new()
            .with_block("wide", 8)
            .store(pointer.clone(), stored.clone()),
    );
    let shared = read_root(
        MachineIntegerType::UInt64,
        ProgramPoint::at(&after),
        Box::new(pointer.clone()),
        LoadKind::Bits64,
    );
    let empty = PureFactContext::new();
    assert_eq!(
        empty
            .equality_graph
            .uint64_constant_view(V::Shared(&shared)),
        None
    );
    assert!(
        !empty.equality_graph.are_uint64_equal(&shared, &value),
        "raw reads must not recover cached values"
    );
    let equation =
        crate::kernel::memory_history::store_value_equation(after.memory(), &pointer, &stored)
            .unwrap();
    let established = empty.clone().assume_proposition(equation);
    assert!(established.equality_graph.are_uint64_equal(&shared, &value));
    assert_eq!(
        established
            .equality_graph
            .uint64_constant_view(V::Shared(&shared)),
        Some(0xfedc_ba98_7654_3210)
    );
    assert_eq!(
        empty
            .equality_graph
            .uint64_constant_view(V::Shared(&shared)),
        None
    );
    let (point, address, kind) = shared
        .borrowed_read_descriptor()
        .expect("a read descriptor");
    assert_eq!(
        (point.clone(), address.clone(), kind),
        (ProgramPoint::at(&after), pointer, LoadKind::Bits64)
    );
}

#[test]
fn shared_wide_endpoint_queries_preserve_exact_sources_and_scope() {
    use crate::kernel::{KernelTermExport, MachineOperandView as V};
    let _session = VerificationSession::enter();
    let a = uint64_var(Variable(984001));
    let b = uint64_var(Variable(984002));
    let source = uint64_var(Variable(984003));
    let root = binary_root!(UInt64, Add, a, b);
    let graph = EqualityGraph::default();
    let exports = KernelTermExport::machine_export_count();
    graph.record_wide_equation_endpoint(V::Shared(&root));
    let recorded = graph.wide_equation_endpoints_equal_to(V::Shared(&root));
    assert_eq!(recorded.len(), 1);
    assert!(matches!(recorded[0].operand_view(), V::Shared(stored) if stored == &root));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let address = integer_address(&Address::symbolic(Variable(984004)));
    let parent = PureFactContext::new().assume_proposition(fact(source.clone(), address));
    let exports = KernelTermExport::machine_export_count();
    assert!(
        parent
            .equality_graph
            .wide_equation_endpoints_equal_to(V::Shared(&root))
            .is_empty()
    );
    let edge = fact(source.clone(), root.clone());
    let child = parent.clone().assume_proposition(edge.clone());
    assert!(
        child
            .equality_graph
            .are_uint64_equal(V::Shared(&root), &source)
    );
    assert!(
        child
            .equality_graph
            .are_uint64_equal(&source, V::Shared(&root))
    );
    assert!(
        !parent
            .equality_graph
            .are_uint64_equal(&source, V::Shared(&root))
    );
    let shared = child
        .equality_graph
        .wide_equation_endpoints_equal_to(V::Shared(&root));
    assert!(
        shared
            .iter()
            .any(|member| member.operand_view().variable() == V::Shared(&source).variable())
    );
    assert!(
        parent
            .equality_graph
            .wide_equation_endpoints_equal_to(V::Shared(&root))
            .is_empty()
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn machine_observation_cast_round_trip_is_congruent_inside_arithmetic() {
    use crate::kernel::{CompareRelation, IntegerTerm, MachineIntegerType};
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = word_call(
            format,
            "opaque_round_trip_probe",
            vec![int32_var(Variable(989801))],
        );
        let observed = shared_machine(format, leaf.clone());
        let round_trip = integer_to_machine(format, IntegerTerm::Machine(observed));
        let parent = |left: KernelTerm| binary_root!(@ format, Add, left, machine_variable(format, Variable(989802)));
        let goal = crate::kernel::StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Shared(&parent(round_trip)),
                crate::kernel::MachineOperandView::Shared(&parent(leaf)),
            ],
        );
        assert_eq!(
            crate::kernel::PureFactContext::new().decide_boolean_operand(goal.producer_view()),
            Some(true),
            "{format:?}"
        );
    }
}

#[test]
fn machine_observation_round_trip_keeps_equality_scope_and_format() {
    use crate::kernel::{CompareRelation, IntegerTerm};
    let _session = VerificationSession::enter();
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let x = machine_variable(format, Variable(989811));
        let y = machine_variable(format, Variable(989812));
        let converted = integer_to_machine(
            format,
            IntegerTerm::Machine(shared_machine(format, x.clone())),
        );
        let goal = StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Shared(&converted),
                crate::kernel::MachineOperandView::Shared(&y),
            ],
        );
        let edge = Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                format,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Shared(&x),
                    crate::kernel::MachineOperandView::Shared(&y),
                ],
            ),
            true,
        );
        let parent = PureFactContext::new();
        assert_eq!(parent.decide_boolean_operand(goal.producer_view()), None);
        let child = parent.clone().assume_proposition(edge.clone());
        assert_eq!(
            child.decide_boolean_operand(goal.producer_view()),
            Some(true)
        );
        assert_eq!(parent.decide_boolean_operand(goal.producer_view()), None);
    }
    // Integer-to-machine conversion is range-checked, not a wrapping cast.
    // Equal widths alone cannot justify converting a negative signed value
    // into its unsigned bit pattern.
    let signed = shared_machine(MachineIntegerType::Int32, int32_literal(u32::MAX));
    let changed_sign = integer_to_machine(MachineIntegerType::UInt32, IntegerTerm::Machine(signed));
    assert_ne!(
        PureFactContext::new().decide_boolean_operand(
            root_condition::int32_equal(changed_sign, int32_literal(u32::MAX)).producer_view()
        ),
        Some(true)
    );
    let wide = shared_machine(MachineIntegerType::UInt64, uint64_literal(1u64 << 32));
    let narrowed = integer_to_machine(MachineIntegerType::UInt32, IntegerTerm::Machine(wide));
    assert_ne!(
        PureFactContext::new().decide_boolean_operand(
            root_condition::int32_equal(narrowed, int32_literal(0)).producer_view()
        ),
        Some(true)
    );
}

#[test]
fn machine_observation_round_trip_covers_each_declared_integer_format() {
    use crate::kernel::IntegerTerm;
    for format in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        let _session = VerificationSession::enter();
        let source = shared_machine(format, int32_var(Variable(989841)));
        let original = IntegerTerm::Machine(source);
        let converted = IntegerTerm::Machine(shared_machine(
            format,
            integer_to_machine(format, original.clone()),
        ));
        assert!(
            EqualityGraph::default().are_integer_equal(&converted, &original),
            "{format:?}"
        );
    }
}

#[test]
fn machine_fold_endpoint_congruence_retains_shared_operands() {
    use crate::kernel::{
        IntegerRangeFoldIndex, IntegerTerm, KernelTermExport, SharedIntegerRangeEndpoint,
    };
    for unsigned in [false, true] {
        let _session = VerificationSession::enter();
        let format = if unsigned {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::Int32
        };
        let x = machine_variable(format, Variable(989921));
        let y = machine_variable(format, Variable(989922));
        let fold = |value: KernelTerm| {
            // The written operator at `format`, read as an `int32` endpoint
            // (the root `machine_arithmetic(Int32, ..)` imported it to).
            let one = if unsigned {
                uint64_literal(1)
            } else {
                int32_literal(1)
            };
            let root = KernelTerm::machine_binary_shared_as(
                MachineIntegerType::Int32,
                format,
                MachineBinaryOp::Add,
                [value, one],
            );
            let endpoint = SharedIntegerRangeEndpoint::from_shared(int32_literal(0))
                .unwrap()
                .with_shared_operand(root)
                .unwrap();
            assert!(!endpoint.machine_operand().has_boxed_operand());
            let index = if unsigned {
                IntegerRangeFoldIndex::UInt64 {
                    start: endpoint.clone(),
                    end: endpoint,
                }
            } else {
                IntegerRangeFoldIndex::Int32 {
                    start: endpoint.clone(),
                    end: endpoint,
                }
            };
            IntegerTerm::range_fold(
                index,
                IntegerTerm::constant_i64(0),
                Variable(989923),
                Variable(989924),
                IntegerTerm::var(Variable(989923)),
            )
        };
        let left = fold(x.clone());
        let right = fold(y.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_integer_equal(&left, &right));
        if unsigned {
            graph.add_uint64_equality(&x, &y);
        } else {
            graph.add_int32_equality(&x, &y);
        }
        assert!(graph.are_integer_equal(&left, &right));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
