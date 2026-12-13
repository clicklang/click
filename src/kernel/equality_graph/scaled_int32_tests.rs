use super::*;
use crate::kernel::test_terms::{
    conditions, folded_multiply, int32_literal, int32_var, scale_int32_root, scaled_int32_root,
    scaled_int64_root, uint32_literal,
};

fn scalar(id: u64) -> KernelTerm {
    int32_var(Variable(id))
}
fn offset(id: u64) -> AddressOffset {
    AddressOffset::variable(Variable(id))
}
fn scaled(id: u64, width: i64) -> AddressOffset {
    scale_int32_root(scalar(id), width)
}
fn nested(term: AddressOffset) -> AddressOffset {
    AddressOffset::raw_add(term, offset(90))
}

#[test]
fn scaled_int32_congruence_propagates_early_and_late_into_addition_aliases() {
    for early in [false, true] {
        let mut graph = EqualityGraph::default();
        if early {
            graph.add_int32_equality(&scalar(1), &scalar(2));
        }
        graph.add_offset_equality(&(nested(scaled(1, 4))).clone(), &offset(10).clone());
        graph.add_offset_equality(&(nested(scaled(3, 4))).clone(), &offset(11).clone());
        let parent = graph.clone();
        let sibling = graph.clone();
        if !early {
            graph.add_int32_equality(&scalar(1), &scalar(2));
        }
        assert!(!graph.are_offsets_equal(&offset(10).clone(), &offset(11).clone()));
        graph.add_int32_equality(&scalar(3), &scalar(2));
        assert!(graph.are_offsets_equal(&offset(11).clone(), &offset(10).clone()));
        assert!(!parent.are_offsets_equal(&offset(10).clone(), &offset(11).clone()));
        assert!(!sibling.are_offsets_equal(&offset(10).clone(), &offset(11).clone()));
        assert!(!graph.are_offsets_equal(&scaled(1, 4).clone(), &scaled(3, 8).clone()));
        for unsigned in [false, true] {
            let wide = |id| scaled_int64_root(scalar(id), 4, unsigned);
            assert!(!graph.are_offsets_equal(&scaled(1, 4).clone(), &wide(1).clone()));
            assert!(!graph.are_offsets_equal(&wide(1).clone(), &wide(3).clone()));
        }
    }
    let mut graph = EqualityGraph::default();
    graph.add_offset_equality(&scaled(1, 4).clone(), &scaled(2, 4).clone());
    assert!(!graph.are_int32_equal(&scalar(1), &scalar(2)));
}

#[test]
fn scaled_int32_literals_join_folded_constants_without_overflow() {
    for value in [0, 1, u32::MAX, i32::MIN as u32] {
        for early in [false, true] {
            let mut graph = EqualityGraph::default();
            let literal = int32_literal(value);
            if early {
                graph.add_int32_equality(&scalar(1), &literal);
            }
            graph.add_offset_equality(&(nested(scaled(1, 4))).clone(), &offset(10).clone());
            if !early {
                graph.add_int32_equality(&literal, &scalar(1));
            }
            let folded = scale_int32_root(literal.clone(), 4);
            assert!(
                graph.are_offsets_equal(&offset(10).clone(), &(nested(folded.clone())).clone())
            );
            let explicit = scaled_int32_root(literal, 4);
            assert!(graph.are_offsets_equal(&explicit.clone(), &folded.clone()));
        }
    }
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&scalar(1), &int32_literal(2));
    assert!(!graph.are_offsets_equal(
        &scaled(1, i64::MAX).clone(),
        &AddressOffset::constant(-2).clone()
    ));
}

#[test]
fn scaled_int32_restriction_removes_only_unsupported_consequences() {
    let equality = crate::kernel::test_terms::root_condition::int32_equal(scalar(1), scalar(2));
    let explicit = StoredConditionTerm::address_offset_equal(&scaled(2, 4), &offset(10));
    let context = PureFactContext::new()
        .assume_condition_field(equality.clone(), true)
        .assume_condition_field(explicit.clone(), true);
    assert!(
        context
            .equality_graph
            .are_offsets_equal(&scaled(1, 4).clone(), &offset(10).clone())
    );
    let restricted = context.restricted_to_stored_facts(&[(equality, true)], &[]);
    assert!(
        restricted
            .equality_graph
            .are_offsets_equal(&scaled(1, 4).clone(), &scaled(2, 4).clone())
    );
    assert!(
        !restricted
            .equality_graph
            .are_offsets_equal(&scaled(1, 4).clone(), &offset(10).clone())
    );
}

/// The byte offset of `x * 4` at stride one, the spelling `(char *)p + x * 4`
/// keeps when it is formed.
fn byte_product(id: u64, stride: u32, product_first: bool) -> AddressOffset {
    let (left, right) = if product_first {
        (scalar(id), int32_literal(stride))
    } else {
        (int32_literal(stride), scalar(id))
    };
    scale_int32_root(folded_multiply(left, right), 1)
}

fn no_overflow(id: u64, stride: u32, product_first: bool) -> crate::kernel::StoredConditionTerm {
    if product_first {
        conditions::signed_multiply_overflows(scalar(id), int32_literal(stride))
    } else {
        conditions::signed_multiply_overflows(int32_literal(stride), scalar(id))
    }
}

/// `!signed_multiply_overflows(x, 4)` joins the byte offset of `x * 4` to
/// element `x` at stride four, whichever is registered first: the fact before
/// either offset node exists, or after both are named by other equalities.
/// Either operand order of the product is read. A fork made before the fact
/// keeps the offsets apart.
#[test]
fn a_byte_product_joins_its_element_offset_in_either_registration_order() {
    for product_first in [true, false] {
        for fact_first in [true, false] {
            let mut graph = EqualityGraph::default();
            if fact_first {
                assert!(graph.add_condition(&no_overflow(1, 4, product_first), false));
            }
            graph.add_offset_equality(
                &(nested(byte_product(1, 4, product_first))).clone(),
                &offset(10).clone(),
            );
            graph.add_offset_equality(&(nested(scaled(1, 4))).clone(), &offset(11).clone());
            let before = graph.clone();
            if !fact_first {
                assert!(!graph.are_offsets_equal(&offset(10).clone(), &offset(11).clone()));
                assert!(graph.add_condition(&no_overflow(1, 4, product_first), false));
            }
            assert!(
                graph.are_offsets_equal(&offset(10).clone(), &offset(11).clone()),
                "product_first={product_first}, fact_first={fact_first}"
            );
            assert!(graph.are_offsets_equal(
                &byte_product(1, 4, product_first).clone(),
                &scaled(1, 4).clone()
            ));
            assert_eq!(
                before.are_offsets_equal(&offset(10).clone(), &offset(11).clone()),
                fact_first,
                "a fork before the fact must not see it"
            );
        }
    }
}

#[test]
fn stored_unsigned_stride_names_the_same_byte_product() {
    use crate::kernel::OverflowOperation;
    let _session = crate::kernel::VerificationSession::enter();
    let ty = MachineIntegerType::Int32;
    let variable = scalar(1);
    let stride = uint32_literal(4).with_machine_observation_type(ty);
    let root =
        KernelTerm::boolean_overflow_raw(ty, OverflowOperation::Multiply, [variable, stride]);
    let fact = StoredConditionTerm::from_root(root.clone()).unwrap();
    let mut graph = EqualityGraph::default();
    assert!(graph.add_condition(&fact, false));
    assert!(graph.are_offsets_equal(&byte_product(1, 4, true), &scaled(1, 4)));
}

/// Without the fact the two offsets differ where `x * 4` wraps, so nothing
/// joins them: no fact, an overflow fact that holds, another stride, another
/// index, a stride of one, or two symbolic operands.
#[test]
fn a_byte_product_stays_apart_without_its_no_overflow_fact() {
    let unrelated = |condition: Option<(crate::kernel::StoredConditionTerm, bool)>| {
        let mut graph = EqualityGraph::default();
        if let Some((condition, value)) = condition {
            graph.add_condition(&condition, value);
        }
        graph.are_offsets_equal(&byte_product(1, 4, true).clone(), &scaled(1, 4).clone())
    };
    assert!(!unrelated(None));
    assert!(!unrelated(Some((no_overflow(1, 4, true), true))));
    assert!(!unrelated(Some((no_overflow(1, 8, true), false))));
    assert!(!unrelated(Some((no_overflow(2, 4, true), false))));
    let mut graph = EqualityGraph::default();
    graph.add_condition(&no_overflow(1, 8, true), false);
    assert!(!graph.are_offsets_equal(&byte_product(1, 8, true).clone(), &scaled(1, 4).clone()));
    assert!(graph.are_offsets_equal(&byte_product(1, 8, true).clone(), &scaled(1, 8).clone()));
    assert!(!unrelated(Some((no_overflow(1, 1, true), false))));
    assert!(!unrelated(Some((
        conditions::signed_multiply_overflows(scalar(1), scalar(2)),
        false
    ))));
    // (x * 4) * 1 cannot overflow even when x * 4 wraps.
    let inner = folded_multiply(scalar(1), int32_literal(4));
    let one = int32_literal(1);
    for factors in [[&inner, &one], [&one, &inner]] {
        let outer = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            crate::kernel::OverflowOperation::Multiply,
            factors.map(crate::kernel::MachineOperandView::Shared),
        );
        assert!(!unrelated(Some((outer, false))));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/scaled_int32_tests.rs");
}

/// The affine form of an offset is the same read from the old value or from
/// its shared handle, so the e-graph's offset atoms do not change when an
/// old offset is replaced by its handle.
#[test]
fn affine_form_is_the_same_for_old_offsets_and_their_handles() {
    let _session = crate::kernel::VerificationSession::enter();
    let constant = AddressOffset::constant;
    let add = |a: AddressOffset, b: AddressOffset| AddressOffset::raw_add(a, b);
    let variable = |id| AddressOffset::variable(Variable(id));
    let mut values = vec![constant(-8), constant(0), constant(12), variable(994201)];
    for width in [1, 4, -8] {
        values.push(scaled_int32_root(int32_var(Variable(994202)), width));
        values.push(scaled_int32_root(int32_literal(3), width));
        for unsigned in [false, true] {
            values.push(scaled_int64_root(
                int32_var(Variable(994203)),
                width,
                unsigned,
            ));
        }
    }
    let leaves = values.len();
    for index in 0..leaves {
        values.push(add(variable(994201), values[index].clone()));
        values.push(add(
            add(values[index].clone(), constant(4)),
            variable(994201),
        ));
    }
    for old in &values {
        let shared = old.shared().clone();
        assert_eq!(AffineOffset::of(&shared), AffineOffset::of(old), "{old:?}");
    }
}
