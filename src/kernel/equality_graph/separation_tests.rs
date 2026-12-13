use super::*;
use crate::kernel::VerificationSession;

fn pointer(id: u64) -> Address {
    Address::symbolic(Variable(990_000 + id))
}
fn range(p: &Address, start: u32, end: u32) -> MemoryRange {
    MemoryRange::new_with_element_width(p.clone(), start.into(), end.into(), 8)
}
fn separate(a: &Address, b: &Address) -> Proposition {
    Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(range(a, 0, 1))),
        right: Box::new(Resource::Memory(range(b, 0, 1))),
    }
}

fn numeric(a: &Address, b: &Address) -> crate::kernel::StoredConditionTerm {
    StoredConditionTerm::uint64_equal(
        OldMachineTerm::integer_address(a.clone()),
        OldMachineTerm::integer_address(b.clone()),
    )
}
fn different(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(numeric(a, b), false)
}
fn alias(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
        true,
    )
}

#[test]
fn address_separation_follows_checked_graph_aliases_early_and_late() {
    let _session = VerificationSession::enter();
    let (a, b, c, d) = (pointer(1), pointer(2), pointer(3), pointer(4));
    let source = separate(&a, &b);
    for early in [false, true] {
        let mut context = PureFactContext::new();
        if early {
            context = context.assume_proposition(source.clone());
        }
        context.equality_graph.add_checked_read_equality(&c, &b);
        context = context.assume_proposition(alias(&c, &d));
        if !early {
            context = context.assume_proposition(source.clone());
        }
        for (a, b) in [(&a, &d), (&d, &a)] {
            for field in [
                WrittenPointerEquality::Address([a, b]).stored(),
                numeric(a, b),
            ] {
                assert_eq!(
                    context
                        .equality_graph
                        .address_separation_source(field.producer_view())
                        .as_ref(),
                    Some(&source)
                );
            }
            assert!(context.contains_known(&different(a, b)));
            assert_eq!(
                context.decide_boolean_operand(numeric(a, b).producer_view()),
                Some(false)
            );
            let deferred = context.clone().defer_non_exact_condition_reasoning();
            assert_eq!(
                crate::kernel::reasoning::decide_stored_with_facts(
                    &deferred,
                    &ExecutionFacts::new(),
                    &numeric(a, b)
                ),
                Some(false)
            );
        }
    }
}

#[test]
fn address_separation_preserves_scope_alias_and_exact_sources() {
    let _session = VerificationSession::enter();
    let (a, b, c) = (pointer(10), pointer(11), pointer(12));
    let source = separate(&a, &b);
    let parent = PureFactContext::new().assume_proposition(source.clone());
    let equation = alias(&b, &c);
    let child = parent.clone().assume_proposition(equation.clone());
    assert!(child.contains_known(&different(&a, &c)));
    assert!(!parent.contains_known(&different(&a, &c)));
    assert!(
        !PureFactContext::new()
            .assume_proposition(equation)
            .contains_known(&different(&a, &c))
    );
    assert!(
        !child
            .restricted_to_facts(&[], &[])
            .contains_known(&different(&a, &c))
    );
    let (_, premises) = crate::kernel::assumptions::collect_consulted_premises(|| {
        crate::kernel::assumptions::capture_implicit_consulted_premises(|| {
            child.contains_known(&different(&a, &c))
        })
    });
    assert!(premises.contains(&source));
    assert!(child.contains_known(&different(&a, &c)));
}

#[test]
fn numeric_aliases_transfer_only_address_separation_not_pointer_identity() {
    let _session = VerificationSession::enter();
    let (a, b, c) = (pointer(30), pointer(31), pointer(32));
    let equation = Proposition::condition_is(numeric(&b, &c), true);
    let separated = PureFactContext::new().assume_proposition(separate(&a, &b));
    let context = separated.clone().assume_proposition(equation);
    assert!(context.contains_known(&different(&a, &c)));
    assert!(!context.contains_known(&alias(&b, &c)));
    assert!(!separated.contains_known(&different(&a, &c)));
    let same = context.assume_proposition(Proposition::condition_is(numeric(&a, &c), true));
    assert!(
        same.equality_graph
            .address_separation_source(numeric(&a, &c).producer_view())
            .is_none()
    );
}

#[test]
fn empty_unknown_ranges_views_and_pointer_value_inequality_supply_no_address_separation() {
    let _session = VerificationSession::enter();
    let (a, b) = (pointer(40), pointer(41));
    let empty = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(range(&a, 0, 0))),
        right: Box::new(Resource::Memory(range(&b, 0, 1))),
    };
    let unknown = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(crate::kernel::test_terms::int32_range(
            a.clone(),
            crate::kernel::test_terms::int32_literal(0),
            crate::kernel::test_terms::int32_variable(990_050),
        ))),
        right: Box::new(Resource::Memory(range(&b, 0, 1))),
    };
    let views = Proposition::ResourceComposition(
        ResourceContext::new()
            .unchecked_with_fact(ResourceFact::view_memory(range(&a, 0, 1)))
            .unchecked_with_fact(ResourceFact::view_memory(range(&b, 0, 1))),
    );
    let unequal = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(
            &Pointer::new(a.clone(), ProgramType::Int32Pointer),
            &Pointer::new(b.clone(), ProgramType::Int32Pointer),
        ),
        false,
    );
    for source in [empty, unknown, views, unequal] {
        let context = PureFactContext::new().assume_proposition(source);
        assert!(!context.contains_known(&different(&a, &b)));
    }
}

#[test]
fn separated_nonzero_range_starts_use_their_byte_addresses() {
    let _session = VerificationSession::enter();
    let (a, b) = (pointer(60), pointer(61));
    let source = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(range(&a, 2, 3))),
        right: Box::new(Resource::Memory(range(&b, 1, 2))),
    };
    let context = PureFactContext::new().assume_proposition(source);
    assert!(context.contains_known(&different(&a.offset_by_bytes(16), &b.offset_by_bytes(8))));
    assert!(!context.contains_known(&different(&a, &b)));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/separation_tests.rs");
}

#[test]
fn constant_anchor_comparisons_do_not_require_an_application_node() {
    let _session = VerificationSession::enter();
    let p = Address::null();
    let context = PureFactContext::new().assume_proposition(separate(&p, &p));
    assert!(!context.addresses_separated_by_class(&numeric(&p, &p)));
}

#[test]
fn numeric_address_equations_select_the_written_comparison_node() {
    let _session = VerificationSession::enter();
    let word = |id: u64| OldMachineTerm::var(Variable(990_100 + id));
    let symbolic = pointer(50);
    let numeric_word =
        Address::from_integer_address(crate::kernel::MachineOperandView::Old(&word(1)))
            .expect("numeric test address");
    let addresses = [
        symbolic.clone(),
        symbolic.with_offset(AddressOffset::constant(8)),
        pointer(51),
        numeric_word.clone(),
        numeric_word.with_offset(AddressOffset::constant(4)),
        Address::null(),
    ];
    for a in &addresses {
        for b in &addresses {
            let condition = StoredConditionTerm::numeric_pointer_address_equal(a, b);
            let Some((format, relation, operands)) = condition.producer_view().comparison() else {
                continue;
            };
            let (written_format, written_relation, written) = condition
                .written_comparison_operands()
                .expect("written comparison");
            assert_eq!((written_format, written_relation), (format, relation));
            let mut classes = terms::TermClasses::default();
            let selected = classes.machine_comparison_node(format, relation, operands);
            let exported = classes.machine_comparison_node(
                format,
                relation,
                written.map(crate::kernel::MachineOperandView::Old),
            );
            assert!(selected.is_some(), "{a:?} {b:?}");
            assert_eq!(selected, exported, "{a:?} {b:?}");
        }
    }
}
