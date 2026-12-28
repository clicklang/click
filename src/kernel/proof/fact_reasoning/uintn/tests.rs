use super::*;
use crate::kernel::{AlgebraicType, Variable, VerificationSession};

#[test]
fn each_of_the_sixty_four_bit_assignments_can_refute_an_identity() {
    let _session = VerificationSession::enter();
    let ty = KernelType::Algebraic(AlgebraicType::parameter("T".to_owned()));
    let call = |op: Op, args| KernelTerm::call(&op.signature("T").unwrap(), args).unwrap();
    let inputs: Vec<_> = (0..7)
        .map(|i| KernelTerm::variable(ty.clone(), Variable(110 + i)))
        .collect();
    let zero = call(Op::Literal, vec![KernelTerm::integer_literal(0.into())]);
    let and = |x, y| call(Op::And, vec![x, y]);
    // For this particular assignment the conjunction has a one. Omitting
    // any combination of columns would falsely prove a word equality.
    for assignment in 0..64 {
        let conjunction = inputs[..6]
            .iter()
            .enumerate()
            .map(|(i, x)| {
                if (assignment >> i) & 1 == 1 {
                    x.clone()
                } else {
                    call(Op::Complement, vec![x.clone()])
                }
            })
            .reduce(and)
            .unwrap();
        assert_eq!(
            bits::equal_at_every_position(&conjunction, &zero, &[], "T"),
            Some(false),
            "assignment {assignment}"
        );
    }
    let seventh = inputs.into_iter().reduce(and).unwrap();
    assert_eq!(
        bits::equal_at_every_position(&seventh, &zero, &[], "T"),
        None
    );
}

#[test]
fn powers_keep_their_count_and_never_become_negative_coefficients() {
    let _session = VerificationSession::enter();
    let literal = |n: u8| {
        KernelTerm::call(
            &Op::Literal.signature("T").unwrap(),
            vec![KernelTerm::integer_literal(n.into())],
        )
        .unwrap()
    };
    for count in 0..=126 {
        assert_eq!(scale(&literal(count), "T"), Poly::constant(1_i128 << count));
    }
    let last = literal(127);
    assert_eq!(scale(&last, "T"), Poly::atom(Atom::Power(last.id())));
    for n in 0..=u8::MAX {
        let actual = power_of_two(&literal(n), "T");
        let expected = (0..8).find(|&k| n == 1 << k).map(ShiftCount::Literal);
        assert_eq!(actual, expected);
        assert_eq!(power_of_two(&literal(n), "U"), None);
    }
}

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

#[test]
fn observed_division_needs_the_same_operation_operands_and_nonzero_divisor() {
    let _session = VerificationSession::enter();
    let ty = KernelType::Algebraic(AlgebraicType::parameter("T".to_owned()));
    let x = KernelTerm::variable(ty.clone(), Variable(1004));
    let y = KernelTerm::variable(ty.clone(), Variable(1005));
    let z = KernelTerm::variable(ty, Variable(1006));
    let call = |op: Op, args| KernelTerm::call(&op.signature("T").unwrap(), args).unwrap();
    let observe = |a: &KernelTerm| call(Op::Observe, vec![a.clone()]);
    let nonzero = |a: &KernelTerm, truth| Comparison {
        left: observe(a),
        right: KernelTerm::integer_literal(0.into()),
        op: Relation::NotEqual,
        truth,
    };
    use Arithmetic::{TruncatingQuotient as Q, TruncatingRemainder as R};
    for (op, good, bad) in [(Op::Divide, Q, R), (Op::Remainder, R, Q)] {
        let actual = observe(&call(op, vec![x.clone(), y.clone()]));
        for (operator, a, b, valid) in [
            (good, &x, &y, true),
            (bad, &x, &y, false),
            (good, &x, &z, false),
            (good, &z, &y, false),
            (good, &y, &x, false),
        ] {
            let exact_result =
                KernelTerm::integer_operation(operator, vec![observe(a), observe(b)]).unwrap();
            let mut goal = Comparison {
                left: actual.clone(),
                right: exact_result,
                op: Relation::Equal,
                truth: true,
            };
            for _ in 0..2 {
                assert_eq!(exact(&goal, &[nonzero(&y, true)], "T") == Some(true), valid);
                assert_ne!(exact(&goal, &[], "T"), Some(true));
                assert_ne!(exact(&goal, &[nonzero(&z, true)], "T"), Some(true));
                assert_ne!(exact(&goal, &[nonzero(&y, false)], "T"), Some(true));
                goal.truth = false;
                assert_ne!(exact(&goal, &[nonzero(&y, true)], "T"), Some(true));
                goal.truth = true;
                std::mem::swap(&mut goal.left, &mut goal.right);
            }
        }
    }
}
