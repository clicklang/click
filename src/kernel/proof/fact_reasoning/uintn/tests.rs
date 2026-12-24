use super::*;
use crate::kernel::{AlgebraicType, Variable, VerificationSession};

/// Independently check both directions of the carry rule, including
/// negated comparisons. In particular equality at M is a carry and a
/// sum equal to the left word has no carry.
#[test]
fn selected_comparisons_agree_with_byte_addition() {
    let _session = VerificationSession::enter();
    let ty = KernelType::Algebraic(AlgebraicType::parameter("T".to_owned()));
    let a = KernelTerm::variable(ty.clone(), Variable(101));
    let b = KernelTerm::variable(ty, Variable(102));
    let call = |op: Op, args| KernelTerm::call(&op.signature("T").unwrap(), args).unwrap();
    let sum = call(Op::Add, vec![a.clone(), b.clone()]);
    let exact_sum = KernelTerm::integer_operation(
        Arithmetic::Add,
        vec![
            call(Op::Observe, vec![a.clone()]),
            call(Op::Observe, vec![b]),
        ],
    )
    .unwrap();
    let modulus = call(Op::Modulus, vec![]);

    // Cache the attainable pairs of orderings, so each possible
    // implication costs a fixed number of comparisons.
    let mut pairs = std::collections::BTreeSet::new();
    for x in 0..=u8::MAX {
        for y in 0..=u8::MAX {
            pairs.insert((
                (u16::from(x) + u16::from(y)).cmp(&256),
                x.wrapping_add(y).cmp(&x),
            ));
        }
    }
    assert_eq!(pairs.len(), 4);
    use Relation::*;
    let relations = [
        Equal,
        NotEqual,
        LessThan,
        LessEqual,
        GreaterThan,
        GreaterEqual,
    ];
    let holds = |c: &Comparison, order: std::cmp::Ordering| {
        c.truth
            == match c.op {
                Equal => order.is_eq(),
                NotEqual => order.is_ne(),
                LessThan => order.is_lt(),
                LessEqual => order.is_le(),
                GreaterThan => order.is_gt(),
                GreaterEqual => order.is_ge(),
            }
    };
    let mut proved = [0; 2];
    for op in relations {
        for truth in [false, true] {
            let given = Comparison {
                left: exact_sum.clone(),
                right: modulus.clone(),
                op,
                truth,
            };
            for op in relations {
                for truth in [false, true] {
                    let result = Comparison {
                        left: sum.clone(),
                        right: a.clone(),
                        op,
                        truth,
                    };
                    if exact(&result, std::slice::from_ref(&given), "T") == Some(true) {
                        proved[0] += 1;
                        assert!(
                            pairs
                                .iter()
                                .all(|&(p, q)| !holds(&given, p) || holds(&result, q))
                        );
                    }
                    if exact(&given, std::slice::from_ref(&result), "T") == Some(true) {
                        proved[1] += 1;
                        assert!(
                            pairs
                                .iter()
                                .all(|&(p, q)| !holds(&result, q) || holds(&given, p))
                        );
                    }
                }
            }
        }
    }
    assert!(proved.iter().all(|&n| n > 0), "{proved:?}");
}
