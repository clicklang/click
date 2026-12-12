//! Trusted symbolic laws of Integer truncation toward zero. Each constructor
//! retains its divisor/sign premises; native definedness and widths are separate.
use super::prelude::*;
use crate::kernel::IntegerComparisonOperator as Comparison;

pub(crate) fn integer_truncation_law_requirements(name: &str) -> Option<usize> {
    Some(match name {
        "click::integer::truncation_identity" => 1,
        "click::integer::quotient_negate_divisor" | "click::integer::remainder_negate_divisor" => 2,
        "click::integer::positive_divisor_remainder_lower"
        | "click::integer::positive_divisor_remainder_upper" => 2,
        "click::integer::nonnegative_dividend_remainder"
        | "click::integer::nonpositive_dividend_remainder" => 2,
        _ => return None,
    })
}

pub(crate) fn prove_integer_truncation_law(
    name: &str,
    n: SharedIntegerTerm,
    d: SharedIntegerTerm,
) -> Option<Theorem> {
    integer_truncation_law_requirements(name)?;
    // TODO((B) SharedIntegerTerm Deref removal): state the laws over the
    // shared operands once Integer addition, subtraction and truncating
    // division have shared folding constructors.
    let (n, d) = (n.as_ref().clone(), d.as_ref().clone());
    let zero = IntegerTerm::constant_i64(0);
    let one = IntegerTerm::constant_i64(1);
    let condition =
        |op: Comparison, left, right| Proposition::condition_is(op.written(left, right), true);
    let nonzero = condition(Comparison::NotEqual, d.clone().into(), zero.clone().into());
    let positive = condition(Comparison::LessThan, zero.clone().into(), d.clone().into());
    let remainder = IntegerTerm::truncating_remainder(n.clone(), d.clone());
    let negative = |term: IntegerTerm| IntegerTerm::Negate(term.into());
    let negative_nonzero = condition(
        Comparison::NotEqual,
        negative(d.clone()).into(),
        zero.clone().into(),
    );
    let (premises, conclusion) = match name {
        "click::integer::quotient_negate_divisor" => (
            vec![nonzero, negative_nonzero],
            condition(
                Comparison::Equal,
                IntegerTerm::truncating_quotient(n.clone(), d.clone()).into(),
                negative(IntegerTerm::truncating_quotient(n, negative(d))).into(),
            ),
        ),
        "click::integer::remainder_negate_divisor" => (
            vec![nonzero, negative_nonzero],
            condition(
                Comparison::Equal,
                remainder.into(),
                IntegerTerm::truncating_remainder(n, negative(d)).into(),
            ),
        ),
        "click::integer::truncation_identity" => {
            let quotient = IntegerTerm::truncating_quotient(n.clone(), d.clone());
            let reconstructed = IntegerTerm::add(IntegerTerm::multiply(quotient, d), remainder);
            (
                vec![nonzero],
                condition(Comparison::Equal, n.into(), reconstructed.into()),
            )
        }
        "click::integer::positive_divisor_remainder_lower" => (
            vec![nonzero, positive],
            condition(
                Comparison::LessEqual,
                IntegerTerm::subtract(one, d).into(),
                remainder.into(),
            ),
        ),
        "click::integer::positive_divisor_remainder_upper" => (
            vec![nonzero, positive],
            condition(
                Comparison::LessEqual,
                remainder.into(),
                IntegerTerm::subtract(d, one).into(),
            ),
        ),
        "click::integer::nonnegative_dividend_remainder" => (
            vec![
                nonzero,
                condition(Comparison::LessEqual, zero.clone().into(), n.into()),
            ],
            condition(Comparison::LessEqual, zero.into(), remainder.into()),
        ),
        "click::integer::nonpositive_dividend_remainder" => (
            vec![
                nonzero,
                condition(Comparison::LessEqual, n.into(), zero.clone().into()),
            ],
            condition(Comparison::LessEqual, remainder.into(), zero.into()),
        ),
        _ => unreachable!("registered truncation law"),
    };
    Some(Theorem::new(
        premises
            .into_iter()
            .rev()
            .fold(conclusion, |body, premise| {
                Proposition::Implies(Box::new(premise), Box::new(body))
            }),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_traits::{Signed, Zero};

    const N: Variable = Variable(310_001);
    const D: Variable = Variable(310_002);
    const NAMES: [&str; 7] = [
        "click::integer::truncation_identity",
        "click::integer::quotient_negate_divisor",
        "click::integer::remainder_negate_divisor",
        "click::integer::positive_divisor_remainder_lower",
        "click::integer::positive_divisor_remainder_upper",
        "click::integer::nonnegative_dividend_remainder",
        "click::integer::nonpositive_dividend_remainder",
    ];

    // Independent sign/magnitude specification, including negative divisors.
    // This evaluates the emitted symbolic law rather than a constant-folded law.
    fn quotient(n: &BigInt, d: &BigInt) -> BigInt {
        assert!(!d.is_zero());
        let magnitude = n.abs() / d.abs();
        if n.is_negative() != d.is_negative() {
            -magnitude
        } else {
            magnitude
        }
    }
    fn integer(term: &IntegerTerm, n: &BigInt, d: &BigInt) -> BigInt {
        match term {
            IntegerTerm::Variable(v) if *v == N => n.clone(),
            IntegerTerm::Variable(v) if *v == D => d.clone(),
            IntegerTerm::Constant(c) => c.clone(),
            IntegerTerm::Negate(a) => -integer(a, n, d),
            IntegerTerm::Add(a, b) => integer(a, n, d) + integer(b, n, d),
            IntegerTerm::Subtract(a, b) => integer(a, n, d) - integer(b, n, d),
            IntegerTerm::Multiply(a, b) => integer(a, n, d) * integer(b, n, d),
            IntegerTerm::TruncatingQuotient(a, b) => quotient(&integer(a, n, d), &integer(b, n, d)),
            IntegerTerm::TruncatingRemainder(a, b) => {
                let a = integer(a, n, d);
                let b = integer(b, n, d);
                &a - quotient(&a, &b) * b
            }
            _ => panic!("unexpected Integer in truncation law: {term:?}"),
        }
    }
    fn proposition(p: &Proposition, n: &BigInt, d: &BigInt) -> bool {
        match p {
            Proposition::Implies(a, b) => !proposition(a, n, d) || proposition(b, n, d),
            Proposition::ConditionIs(..) => {
                let (operator, [left, right], truth) = p.written_integer_comparison().unwrap();
                let left = integer(&left, n, d);
                let right = integer(&right, n, d);
                let actual = match operator {
                    Comparison::Equal => left == right,
                    Comparison::NotEqual => left != right,
                    Comparison::LessThan => left < right,
                    Comparison::LessEqual => left <= right,
                    _ => panic!("unexpected comparison in truncation law: {operator:?}"),
                };
                actual == truth
            }
            _ => panic!("unexpected proposition in truncation law: {p:?}"),
        }
    }
    #[test]
    fn integer_truncation_laws_match_signed_and_arbitrary_width_oracles() {
        let mut samples: Vec<BigInt> = (-12..=12).map(BigInt::from).collect();
        for width in [31, 63, 127, 255] {
            let power = BigInt::from(1) << width;
            for delta in [-1, 0, 1] {
                let value: BigInt = &power + delta;
                samples.extend([value.clone(), -value]);
            }
        }
        for name in NAMES {
            let law = prove_integer_truncation_law(
                name,
                IntegerTerm::var(N).into(),
                IntegerTerm::var(D).into(),
            )
            .unwrap();
            for n in &samples {
                for d in &samples {
                    assert!(proposition(law.proposition(), n, d), "{name}: n={n}, d={d}");
                }
            }
            // Guard polarity/count is part of the trusted theorem boundary.
            let mut body = law.proposition();
            let mut count = 0;
            while let Proposition::Implies(_, next) = body {
                count += 1;
                body = next;
            }
            assert_eq!(Some(count), integer_truncation_law_requirements(name));
        }
        assert!(
            prove_integer_truncation_law(
                "unknown",
                IntegerTerm::var(N).into(),
                IntegerTerm::var(D).into()
            )
            .is_none()
        );
    }
}
