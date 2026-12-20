use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::effective_type::{CAccessClass, CStructClass};

fn class() -> CAccessClass {
    CAccessClass::Struct(CStructClass::opaque("node"))
}
fn pointer(id: u64) -> Address {
    Address::symbolic(Variable(870_000 + id))
}
fn value(pointer: &Address, checked: bool) -> ProgramValue {
    let value =
        ProgramValue::typed_pointer(pointer.clone(), ProgramType::struct_type("node").ptr());
    if checked {
        value.with_pointer_object_class(Some(class()))
    } else {
        value
    }
}
fn source(name: &str, pointer: &Address) -> Proposition {
    Proposition::Predicate {
        name: name.into(),
        arguments: vec![Term::ProgramValue((value(pointer, true)).into())],
    }
}
fn equal(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
        true,
    )
}
fn can_type(context: &PureFactContext, pointer: &Address) -> bool {
    crate::kernel::spec::refine_object_pointer_argument(
        &mut value(pointer, false),
        &class(),
        &SymbolicMemory::new(),
        context,
    )
}
fn model_source(pointer: &Address, condition: bool) -> Proposition {
    let ty = super::algebraic_tests::model_type(
        "Ref",
        AlgebraicValueType::ObjectPointer(ProgramType::struct_type("node").ptr(), class()),
    );
    let variable = super::algebraic_tests::variable(&ty, 880_001);
    let constructor = AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Constructor {
            variant: "Node".into(),
            fields: vec![AlgebraicValue::Program(value(pointer, true))],
        },
    };
    if condition {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::algebraic_equal(&variable, &constructor),
            true,
        )
    } else {
        Proposition::Equal(
            Term::Algebraic(variable.into()),
            Term::Algebraic(constructor.into()),
        )
    }
}

#[test]
fn integer_address_word_aliases_do_not_supply_an_object_type() {
    let _session = VerificationSession::enter();
    use crate::kernel::test_terms::{numeric_address, root_condition, uint64_var};
    let a = uint64_var(Variable(880_010));
    let b = uint64_var(Variable(880_011));
    let p = Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&a))
        .expect("numeric test address");
    let q = Address::from_integer_address(crate::kernel::MachineOperandView::Shared(&b))
        .expect("numeric test address");
    let context = PureFactContext::new()
        .assume_proposition(source("typed", &p))
        .assume_condition_field(root_condition::uint64_equal(a, b), true);
    assert!(can_type(&context, &p));
    assert!(context.equality_graph.are_uint64_equal(
        &numeric_address(&p, AddressObjectClass::NONE),
        &numeric_address(&q, AddressObjectClass::NONE),
    ));
    assert!(!can_type(&context, &q));
}

#[test]
fn object_type_evidence_follows_early_and_late_pointer_merges() {
    let _session = VerificationSession::enter();
    let (p, q, r) = (pointer(1), pointer(2), pointer(3));
    for source_first in [false, true] {
        let mut context = PureFactContext::new();
        if source_first {
            context = context.assume_proposition(source("typed", &p));
        }
        assert!(!can_type(&context, &q));
        context = context
            .assume_proposition(equal(&p, &q))
            .assume_proposition(equal(&q, &r));
        if !source_first {
            context = context.assume_proposition(source("typed", &p));
        }
        assert!(can_type(&context, &r));
        assert!(!can_type(
            &context,
            &r.with_offset(AddressOffset::constant(4))
        ));
        let other = CAccessClass::Struct(CStructClass::opaque("other"));
        assert!(!crate::kernel::spec::refine_object_pointer_argument(
            &mut value(&r, false),
            &other,
            &SymbolicMemory::new(),
            &context
        ));
    }
}

#[test]
fn object_type_support_is_scoped_to_its_source() {
    let _session = VerificationSession::enter();
    let (p, q) = (pointer(4), pointer(5));
    let alias = equal(&p, &q);
    let parent = PureFactContext::new().assume_proposition(alias.clone());
    let a = source("a", &p);
    let b = source("b", &p);
    let branch = parent
        .clone()
        .assume_proposition(a.clone())
        .assume_proposition(b.clone());
    assert!(can_type(&branch, &q));
    assert!(!can_type(&parent, &q));
    let split = PureFactContext::new()
        .assume_proposition(a)
        .assume_proposition(b);
    assert!(can_type(&split, &p));
    assert!(!can_type(&split, &q));
    assert!(can_type(&split.assume_proposition(alias), &q));
}

#[test]
fn model_type_support_needs_its_model_source() {
    let _session = VerificationSession::enter();
    let (p, q) = (pointer(6), pointer(7));
    for condition in [false, true] {
        let model = model_source(&p, condition);
        let mut context = PureFactContext::new()
            .assume_proposition(model.clone())
            .assume_proposition(equal(&p, &q));
        assert!(can_type(&context, &q));
        let unmodeled = PureFactContext::new().assume_proposition(equal(&p, &q));
        assert!(!can_type(&unmodeled, &q));
        if let Proposition::ConditionIs(condition, _) = model {
            context = context.assume_proposition(Proposition::condition_is(condition, false));
            assert!(context.is_inconsistent());
            assert!(can_type(&context, &q));
        }
    }
}

#[test]
fn goals_alternatives_and_weak_cast_metadata_do_not_admit_type_evidence() {
    let _session = VerificationSession::enter();
    let p = pointer(8);
    let model = model_source(&p, false);
    let Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) = &model else {
        unreachable!()
    };
    let context = PureFactContext::new();
    context
        .equality_graph
        .are_algebraic_equal(AlgebraicOperand::stored(a), AlgebraicOperand::stored(b));
    assert!(!can_type(&context, &p));
    let alternatives = context.clone().assume_proposition(Proposition::Or(
        Box::new(model),
        Box::new(source("other", &p)),
    ));
    assert!(!can_type(&alternatives, &p));
    let weak = ProgramValue::typed_pointer(p.clone(), ProgramType::struct_type("node").ptr())
        .with_contract_pointer_object_class(Some(class()), None, 0, 91);
    let weak = context.assume_proposition(Proposition::Predicate {
        name: "weak".into(),
        arguments: vec![Term::ProgramValue((weak).into())],
    });
    assert!(!can_type(&weak, &p));
}

#[test]
fn object_type_evidence_does_not_bridge_changed_read_states() {
    let _session = VerificationSession::enter();
    let slot = pointer(9);
    let memory = SymbolicMemory::new().with_block(slot.base.clone(), 8);
    let changed = memory
        .clone()
        .store(slot.clone(), value(&pointer(10), false));
    let before = Address::loaded_value(&memory.into(), &slot);
    let after = Address::loaded_value(&changed.into(), &slot);
    let context = PureFactContext::new().assume_proposition(source("old_read", &before));
    assert!(can_type(&context, &before));
    assert!(!can_type(&context, &after));
}

#[test]
fn opaque_call_interning_cannot_supply_another_scopes_type_annotations() {
    let _session = VerificationSession::enter();
    let p = pointer(11);
    let first = SharedPureApplication::intern(
        "opaque".into(),
        vec![PureFunctionArgument::from(value(&p, true))],
    );
    let reused = SharedPureApplication::intern(
        "opaque".into(),
        vec![PureFunctionArgument::from(value(&p, false))],
    );
    assert_eq!(first, reused);
    let scalar = IntegerTerm::PureFunctionApplication(reused.clone());
    let source = Proposition::Equal(
        Term::Integer(scalar.clone().into()),
        Term::Integer(scalar.into()),
    );
    let context = PureFactContext::new().assume_proposition(source);
    assert!(!can_type(&context, &p));
    let ty = super::algebraic_tests::model_type(
        "OpaqueRef",
        AlgebraicValueType::ObjectPointer(ProgramType::struct_type("node").ptr(), class()),
    );
    let model = AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::PureFunctionApplication {
            name: "empty_ref".into(),
            arguments: reused.arguments().to_vec(),
        },
    };
    let context = context.assume_proposition(Proposition::Equal(
        Term::Algebraic(model.clone().into()),
        Term::Algebraic(model.into()),
    ));
    assert!(!can_type(&context, &p));
}

/// `is_a<T>(p)` as a proof states it: the predicate names a pointer that
/// carries no evidence of its own.
fn proved(pointer: &Address, class: &CAccessClass) -> Proposition {
    crate::kernel::object_types::checked_call_type_fact(&value(pointer, false), class)
}
/// A proved fact is about its pointer value, so it reaches an alias through
/// a pointer equality, as the fact itself would.
fn same_pointer(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::pointer_equal(
            &crate::kernel::Pointer::new(a.clone(), ProgramType::struct_type("node").ptr()),
            &crate::kernel::Pointer::new(b.clone(), ProgramType::struct_type("node").ptr()),
        ),
        true,
    )
}

#[test]
fn a_proved_is_a_fact_types_its_pointer_and_its_aliases() {
    let _session = VerificationSession::enter();
    let (p, alias, other) = (pointer(1), pointer(2), pointer(3));
    let context = PureFactContext::new()
        .assume_proposition(proved(&p, &class()))
        .assume_proposition(same_pointer(&p, &alias));
    assert!(can_type(&context, &p));
    assert!(can_type(&context, &alias));
    assert!(!can_type(&context, &other));
    let elsewhere = CAccessClass::Struct(CStructClass::opaque("other"));
    let context = PureFactContext::new().assume_proposition(proved(&p, &elsewhere));
    assert!(!can_type(&context, &p));
}

mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/object_type_tests.rs");
}

#[test]
fn checked_pointer_value_equalities_retain_their_scoped_type_receipts() {
    let _session = VerificationSession::enter();
    let (p, q) = (pointer(21), pointer(22));
    let (ProgramValue::Pointer(p_value), ProgramValue::Pointer(q_value)) =
        (value(&p, true), value(&q, false))
    else {
        unreachable!()
    };
    let equality = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(&p_value, &q_value),
        true,
    );
    let parent = PureFactContext::new();
    let branch = parent.clone().assume_proposition(equality.clone());
    assert!(can_type(&branch, &q));
    assert!(!can_type(&parent, &q));
}
