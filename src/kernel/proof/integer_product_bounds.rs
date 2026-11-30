//! One local, exact Integer product bound. There is no ambient premise search
//! and no machine-width interpretation: callers must separately establish the
//! meaning and definedness of any machine operation they relate to this product.

use super::arithmetic_special::ArithmeticRuleError as Error;
use crate::kernel::{IntegerComparisonOperator, IntegerTerm, Proposition, SharedIntegerTerm};
use num_bigint::BigInt;

/// The two sides of an Integer `<=` fact.
pub(super) fn order(proposition: &Proposition) -> Option<[SharedIntegerTerm; 2]> {
    let (IntegerComparisonOperator::LessEqual, operands, true) =
        proposition.written_integer_comparison()?
    else {
        return None;
    };
    Some(operands)
}

pub(super) fn check(
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    if crate::instrumentation::deadline_exceeded_with_work(5) {
        return Err(Error::WorkLimitExceeded);
    }
    if bounds.len() != 4 {
        return Err(Error::InvalidIntegerProductBounds(node));
    }
    let goal = order(result).ok_or(Error::InvalidOperator(node))?;
    let [goal_left, goal_right] = &goal;
    let (product, target, lower) = if let Some(target) = goal_left.as_const() {
        (goal_right, target, true)
    } else if let Some(target) = goal_right.as_const() {
        (goal_left, target, false)
    } else {
        return Err(Error::InvalidOperator(node));
    };
    let IntegerTerm::Multiply(left, right) = product.as_ref() else {
        return Err(Error::InvalidOperator(node));
    };
    let mut endpoints = Vec::with_capacity(4);
    for (position, index) in bounds.iter().enumerate() {
        let premise = premises.get(*index).ok_or(Error::InvalidPremise(*index))?;
        let [first, second] = order(premise).ok_or(Error::InvalidIntegerProductBounds(node))?;
        let operand = if position < 2 { left } else { right };
        // A bound may name the operand or any observation with its value
        // reading (rule W): a narrow operand of a product is read through its
        // promotion, which `to_integer(a)` as written does not name.
        let names = |bounded: &SharedIntegerTerm| {
            bounded == operand || bounded.value_read() == operand.value_read()
        };
        let endpoint = if position % 2 == 0 && names(&second) {
            first
        } else if position % 2 == 1 && names(&first) {
            second
        } else {
            return Err(Error::InvalidIntegerProductBounds(node));
        };
        if endpoint.as_const().is_none() {
            return Err(Error::InvalidIntegerProductBounds(node));
        }
        endpoints.push(endpoint);
    }
    let endpoints = endpoints
        .iter()
        .map(|term| term.as_const().expect("checked constant endpoint"))
        .collect::<Vec<_>>();
    let bits = |value: &BigInt| {
        usize::try_from(value.bits())
            .unwrap_or(usize::MAX)
            .saturating_add(1)
    };
    // Charge magnitude-dependent multiplication and comparisons before doing
    // any BigInt arithmetic. No source-expression subtree needs to be walked:
    // the four operand identities are shared Integer DAG node identities.
    let mut work = bits(target);
    for a in &endpoints[..2] {
        for b in &endpoints[2..] {
            work =
                work.saturating_add(bits(a).saturating_mul(bits(b)))
                    .saturating_add(8usize.saturating_mul(
                        bits(a).saturating_add(bits(b)).saturating_add(bits(target)),
                    ));
        }
    }
    if crate::instrumentation::deadline_exceeded_with_work(work) {
        return Err(Error::WorkLimitExceeded);
    }
    if endpoints[0] > endpoints[1] || endpoints[2] > endpoints[3] {
        return Err(Error::InvalidIntegerProductBounds(node));
    }
    let products = [
        endpoints[0] * endpoints[2],
        endpoints[0] * endpoints[3],
        endpoints[1] * endpoints[2],
        endpoints[1] * endpoints[3],
    ];
    let follows = if lower {
        products.iter().all(|product| target <= product)
    } else {
        products.iter().all(|product| product <= target)
    };
    follows.then_some(()).ok_or(Error::NodeResultMismatch(node))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Variable;

    fn le(left: IntegerTerm, right: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(left.into(), right.into()),
            true,
        )
    }

    fn inputs(x: &IntegerTerm, y: &IntegerTerm, ends: &[BigInt; 4]) -> Vec<Proposition> {
        vec![
            le(IntegerTerm::constant(ends[0].clone()), x.clone()),
            le(x.clone(), IntegerTerm::constant(ends[1].clone())),
            le(IntegerTerm::constant(ends[2].clone()), y.clone()),
            le(y.clone(), IntegerTerm::constant(ends[3].clone())),
        ]
    }

    fn goal(x: &IntegerTerm, y: &IntegerTerm, bound: BigInt, lower: bool) -> Proposition {
        let product = IntegerTerm::multiply(x.clone(), y.clone());
        let bound = IntegerTerm::constant(bound);
        if lower {
            le(bound, product)
        } else {
            le(product, bound)
        }
    }

    fn variables() -> (IntegerTerm, IntegerTerm) {
        (
            IntegerTerm::var(Variable(700)),
            IntegerTerm::var(Variable(701)),
        )
    }

    #[test]
    fn product_bounds_match_an_exhaustive_small_integer_oracle() {
        let (x, y) = variables();
        // Include every sign quadrant, singleton zero, and crossing intervals.
        for a in -3i64..=3 {
            for b in a..=3 {
                for c in -3i64..=3 {
                    for d in c..=3 {
                        let values: Vec<_> =
                            (a..=b).flat_map(|i| (c..=d).map(move |j| i * j)).collect();
                        let lo = *values.iter().min().unwrap();
                        let hi = *values.iter().max().unwrap();
                        let premises = inputs(&x, &y, &[a.into(), b.into(), c.into(), d.into()]);
                        for (bound, lower, valid) in [
                            (lo, true, true),
                            (lo - 1, true, true),
                            (lo + 1, true, false),
                            (hi, false, true),
                            (hi + 1, false, true),
                            (hi - 1, false, false),
                        ] {
                            assert_eq!(
                                check(
                                    0,
                                    &[0, 1, 2, 3],
                                    &premises,
                                    &goal(&x, &y, bound.into(), lower)
                                )
                                .is_ok(),
                                valid,
                                "[{a}, {b}] * [{c}, {d}], bound {bound}, lower {lower}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn product_bounds_establish_wide_signed_ranges_without_host_width_arithmetic() {
        let (x, y) = variables();
        let ends = [
            -(BigInt::from(1) << 63usize),
            (BigInt::from(1) << 63usize) - 1,
            -(BigInt::from(1) << 31usize),
            (BigInt::from(1) << 31usize) - 1,
        ];
        let premises = inputs(&x, &y, &ends);
        for width in [96usize, 128, 256] {
            let limit = BigInt::from(1) << (width - 1usize);
            for (bound, lower) in [(-&limit, true), (&limit - 1, false)] {
                assert_eq!(
                    check(0, &[0, 1, 2, 3], &premises, &goal(&x, &y, bound, lower)),
                    Ok(())
                );
            }
        }
        // Both signed minima multiply to +2^94, outside signed 95 bits.
        let too_small = (BigInt::from(1) << 94usize) - 1;
        assert_eq!(
            check(0, &[0, 1, 2, 3], &premises, &goal(&x, &y, too_small, false)),
            Err(Error::NodeResultMismatch(0))
        );
        let large = BigInt::from(1) << 127usize;
        let premises = inputs(&x, &y, &[-&large, &large - 1, -&large, &large - 1]);
        assert_eq!(
            check(
                0,
                &[0, 1, 2, 3],
                &premises,
                &goal(&x, &y, &large - 1, false)
            ),
            Err(Error::NodeResultMismatch(0))
        );
        assert_eq!(
            check(
                0,
                &[0, 1, 2, 3],
                &premises,
                &goal(&x, &y, &large * &large, false)
            ),
            Ok(())
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/integer_product_bounds/tests.rs");
    }
}
