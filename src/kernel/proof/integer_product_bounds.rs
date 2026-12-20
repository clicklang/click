//! One local, exact Integer product bound. There is no ambient premise search
//! and no machine-width interpretation: callers must separately establish the
//! meaning and definedness of any machine operation they relate to this product.

use super::arithmetic_special::ArithmeticRuleError as Error;
use super::integer_interval_bounds::{self, Rule};
use crate::kernel::Proposition;
use num_bigint::BigInt;

pub(super) fn check(
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    integer_interval_bounds::check(Rule::Product, node, bounds, premises, result)
}

pub(super) fn check_products(
    node: usize,
    endpoints: [&BigInt; 4],
    target: &BigInt,
    lower: bool,
) -> Result<(), Error> {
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
    use crate::kernel::{IntegerTerm, Variable};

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
