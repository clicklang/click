//! A wide pointer's element count in the e-graph
//! (`design/rust-slice-values.md`, "Equality"): the count is one more
//! congruence operand of the pointer, and a pointer equality merges it.
use super::*;

pub(super) fn count(id: u64) -> KernelTerm {
    crate::kernel::test_terms::uint64_var(Variable(id))
}
pub(super) fn thin(id: u64) -> Pointer {
    Pointer::new(Address::symbolic(Variable(id)), ProgramType::UInt8.ptr())
}
pub(super) fn wide(pointer: u64, length: u64) -> Pointer {
    thin(pointer).with_element_count_variable(Variable(length))
}
pub(super) fn complete_equal(a: &Pointer, b: &Pointer) -> StoredConditionTerm {
    StoredConditionTerm::written_pointer_equal(&a.clone(), &b.clone())
}

#[test]
fn equal_counts_make_equal_wide_pointers() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut graph = EqualityGraph::default();
    let (s, t) = (wide(950_001, 950_010), wide(950_001, 950_011));
    assert!(!graph.knows_condition(&complete_equal(&s, &t), true));
    assert!(!graph.knows_condition(&complete_equal(&s, &thin(950_001)), true));
    graph.add_uint64_equality(&count(950_010), &count(950_011));
    assert!(graph.knows_condition(&complete_equal(&s, &t), true));
    assert!(!graph.knows_condition(&complete_equal(&s, &thin(950_001)), true));
    assert!(!graph.knows_condition(&complete_equal(&s, &wide(950_002, 950_011)), true));
}

#[test]
fn wide_pointer_equality_merges_the_counts() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut graph = EqualityGraph::default();
    let (s, t) = (wide(950_021, 950_030), wide(950_022, 950_031));
    assert!(!graph.are_uint64_equal(&count(950_030), &count(950_031)));
    graph.add_pointer_equality(&s, &t);
    assert!(graph.are_uint64_equal(&count(950_030), &count(950_031)));
    assert!(graph.are_equal(s.address(), t.address()));
    assert!(graph.provenance_equal(s.provenance(), t.provenance()));
    assert!(graph.knows_condition(&complete_equal(&s, &t), true));
    // The thin parts are equal too: congruence on the remaining operands.
    assert!(graph.knows_condition(&complete_equal(&s.as_ptr(), &t.as_ptr()), true));
}

/// `s == t` on wide pointers lowers to the complete equality, never to an
/// address equality that would drop the counts, and an assumed one gives
/// `s.len() == t.len()`.
#[test]
fn assumed_wide_pointer_equality_gives_count_equality() {
    let _session = crate::kernel::VerificationSession::enter();
    let (s, t) = (wide(950_041, 950_050), wide(950_041, 950_051));
    let condition = StoredConditionTerm::reduced_pointer_equal(&s.clone(), &t.clone());
    assert!(
        condition.producer_view().pointer_values().is_some(),
        "{condition:?}"
    );
    // Their thin parts are one pointer, whose equality reduces as before.
    assert!(
        StoredConditionTerm::reduced_pointer_equal(&s.as_ptr(), &t.as_ptr())
            .producer_view()
            .pointer_values()
            .is_none()
    );
    assert!(matches!(
        crate::kernel::StoredConditionTerm::logical_pointer_equal(&s, &s)
            .root()
            .unwrap()
            .node(),
        crate::kernel::KernelTermNode::PointerEqual(_)
    ));
    assert!(condition.pointer_offset_sides().is_none());
    let kernel = crate::kernel::KernelTerm::pointer_equal([s.shared().clone(), t.shared().clone()]);
    assert!(matches!(
        kernel.node(),
        crate::kernel::KernelTermNode::PointerEqual(_)
    ));
    let context = PureFactContext::new();
    assert!(
        !context
            .equality_graph
            .are_uint64_equal(&count(950_050), &count(950_051))
    );
    let context = context.assume_condition_field(condition, true);
    assert!(
        context
            .equality_graph
            .are_uint64_equal(&count(950_050), &count(950_051))
    );
}

/// A stated spelling advances the input checkpoint even if a query
/// registered both addresses first and the counts already make them equal.
#[test]
fn a_stated_address_equality_is_an_input_after_its_addresses_are_queried() {
    let _session = crate::kernel::VerificationSession::enter();
    let place = |index: u64| {
        let index = crate::kernel::test_terms::uint64_var(Variable(index));
        Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scale_int64_root(index, 1, true),
        )
    };
    let cursor = Address::symbolic(Variable(950_061));
    let (first, second) = (place(950_062), place(950_063));
    let mut graph = EqualityGraph::default();
    graph.add_equality(&cursor, &first);
    graph.add_uint64_equality(&count(950_062), &count(950_063));
    let a = graph.register_address(&cursor);
    let b = graph.register_address(&second);
    assert_eq!(graph.address_class(a), graph.address_class(b));
    let before = graph.input_key();
    graph.add_equality(&cursor, &second);
    assert!(graph.input_key() != before);
}

/// `(p + i) + j` and `p + (i + j)` are one address. The second retains the
/// index a bound is stated on, so it is the class's wide spelling whichever
/// equality comes first.
#[test]
fn the_wide_spelling_keeps_a_whole_index_in_either_order() {
    let _session = crate::kernel::VerificationSession::enter();
    let scaled = |index: KernelTerm| crate::kernel::test_terms::scale_int64_root(index, 1, true);
    let at = |offset| Address::new(AddressBase::ExternalArgument, offset);
    let whole = at(AddressOffset::raw_add(
        AddressOffset::constant(8),
        scaled(count(950_072)),
    ));
    let split = at(AddressOffset::raw_add(
        AddressOffset::raw_add(AddressOffset::constant(8), scaled(count(950_073))),
        scaled(count(950_074)),
    ));
    for spellings in [[&whole, &split], [&split, &whole]] {
        let cursor = Address::symbolic(Variable(950_071));
        let mut graph = EqualityGraph::default();
        for spelling in spellings {
            graph.add_equality(&cursor, spelling);
        }
        assert_eq!(graph.wide_additive_address(&cursor), Some(whole.clone()));
    }
}

/// `6 + k` ends in a wide index too, but not in the complete displacement of
/// the equal `k + n`. Neither replaces the other.
#[test]
fn a_partial_wide_index_does_not_replace_a_split_one() {
    let _session = crate::kernel::VerificationSession::enter();
    let scaled = |index: KernelTerm| crate::kernel::test_terms::scale_int64_root(index, 1, true);
    let at = |offset| Address::new(AddressBase::ExternalArgument, offset);
    let index = || scaled(count(950_082));
    let split = at(AddressOffset::raw_add(index(), scaled(count(950_083))));
    let partial = at(AddressOffset::raw_add(AddressOffset::constant(6), index()));
    for spellings in [[&split, &partial], [&partial, &split]] {
        let cursor = Address::symbolic(Variable(950_081));
        let mut graph = EqualityGraph::default();
        for spelling in spellings {
            graph.add_equality(&cursor, spelling);
        }
        assert_eq!(
            graph.wide_additive_address(&cursor),
            Some(spellings[0].clone())
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/wide_pointer_tests.rs");
}
