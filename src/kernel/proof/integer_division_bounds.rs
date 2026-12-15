//! Locally checked truncating quotient/remainder bounds from four explicit
//! constant endpoints. Divisor intervals must exclude zero. No native
//! definedness, observer range, or ambient premise search is inferred.

use super::arithmetic_special::ArithmeticRuleError as Error;
use super::integer_interval_bounds::{self, Rule};
use crate::kernel::Proposition;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

pub(super) fn check(
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    integer_interval_bounds::check(Rule::Division, node, bounds, premises, result)
}

pub(super) fn check_division(
    node: usize,
    endpoints: [&BigInt; 4],
    target: &BigInt,
    lower: bool,
    remainder: bool,
) -> Result<(), Error> {
    if endpoints[2] <= &BigInt::zero() && endpoints[3] >= &BigInt::zero() {
        return Err(Error::InvalidIntegerDivisionBounds(node));
    }
    let (minimum, maximum) = if remainder {
        let modulus: BigInt = endpoints[2].abs().max(endpoints[3].abs()) - 1;
        let numerator_magnitude = endpoints[0].abs().max(endpoints[1].abs());
        let minimum_divisor = endpoints[2].abs().min(endpoints[3].abs());
        if numerator_magnitude < minimum_divisor {
            (endpoints[0].clone(), endpoints[1].clone())
        } else {
            let lo = if endpoints[0].is_negative() {
                -endpoints[0].abs().min(modulus.clone())
            } else {
                BigInt::zero()
            };
            let hi = if endpoints[1].is_positive() {
                endpoints[1].clone().min(modulus)
            } else {
                BigInt::zero()
            };
            (lo, hi)
        }
    } else {
        let quotients = [
            endpoints[0] / endpoints[2],
            endpoints[0] / endpoints[3],
            endpoints[1] / endpoints[2],
            endpoints[1] / endpoints[3],
        ];
        (
            quotients.iter().min().unwrap().clone(),
            quotients.iter().max().unwrap().clone(),
        )
    };
    let follows = if lower {
        target <= &minimum
    } else {
        &maximum <= target
    };
    follows.then_some(()).ok_or(Error::NodeResultMismatch(node))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{IntegerTerm, Variable};

    fn le(a: IntegerTerm, b: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(a.into(), b.into()),
            true,
        )
    }
    fn inputs(ends: [i64; 4]) -> (Vec<Proposition>, IntegerTerm, IntegerTerm) {
        let a = IntegerTerm::var(Variable(181_001));
        let b = IntegerTerm::var(Variable(181_002));
        (
            vec![
                le(IntegerTerm::constant(ends[0].into()), a.clone()),
                le(a.clone(), IntegerTerm::constant(ends[1].into())),
                le(IntegerTerm::constant(ends[2].into()), b.clone()),
                le(b.clone(), IntegerTerm::constant(ends[3].into())),
            ],
            a,
            b,
        )
    }
    fn goal(
        a: &IntegerTerm,
        b: &IntegerTerm,
        remainder: bool,
        target: i64,
        lower: bool,
    ) -> Proposition {
        let expression = if remainder {
            IntegerTerm::truncating_remainder(a.clone(), b.clone())
        } else {
            IntegerTerm::truncating_quotient(a.clone(), b.clone())
        };
        if lower {
            le(IntegerTerm::constant(target.into()), expression)
        } else {
            le(expression, IntegerTerm::constant(target.into()))
        }
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn division_bounds_match_independent_small_signed_oracles() {
        for lo in -3..=3 {
            for hi in lo..=3 {
                for dlo in -3..=3 {
                    for dhi in dlo..=3 {
                        let (premises, a, b) = inputs([lo, hi, dlo, dhi]);
                        for remainder in [false, true] {
                            for target in -4..=4 {
                                for lower in [false, true] {
                                    let accepted = check(
                                        0,
                                        &[0, 1, 2, 3],
                                        &premises,
                                        &goal(&a, &b, remainder, target, lower),
                                    )
                                    .is_ok();
                                    if dlo <= 0 && dhi >= 0 {
                                        assert!(!accepted);
                                        continue;
                                    }
                                    let valid = (lo..=hi).all(|n| {
                                        (dlo..=dhi).all(|d| {
                                            let value = if remainder { n % d } else { n / d };
                                            if lower {
                                                target <= value
                                            } else {
                                                value <= target
                                            }
                                        })
                                    });
                                    assert!(
                                        !accepted || valid,
                                        "{lo}..{hi} / {dlo}..{dhi}, rem={remainder}, target={target}, lower={lower}"
                                    );
                                    if !remainder {
                                        assert_eq!(accepted, valid);
                                    }
                                    if target == -4 && lower || target == 4 && !lower {
                                        assert!(accepted);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn division_bounds_support_large_values_and_remainder_signs() {
        let (_, a, b) = inputs([0, 0, 1, 1]);
        let maximum: BigInt = (BigInt::from(1) << 127u32) - 1;
        let p = vec![
            le(IntegerTerm::constant(-&maximum), a.clone()),
            le(a.clone(), IntegerTerm::constant(maximum.clone())),
            le(IntegerTerm::constant(1.into()), b.clone()),
            le(b.clone(), IntegerTerm::constant(2147483647.into())),
        ];
        for remainder in [false, true] {
            let term = if remainder {
                IntegerTerm::truncating_remainder(a.clone(), b.clone())
            } else {
                IntegerTerm::truncating_quotient(a.clone(), b.clone())
            };
            let bound = if remainder {
                BigInt::from(2147483646)
            } else {
                maximum.clone()
            };
            assert!(
                check(
                    0,
                    &[0, 1, 2, 3],
                    &p,
                    &le(term.clone(), IntegerTerm::constant(bound.clone()))
                )
                .is_ok()
            );
            assert!(
                check(
                    0,
                    &[0, 1, 2, 3],
                    &p,
                    &le(IntegerTerm::constant(-bound), term)
                )
                .is_ok()
            );
        }
        let (p, a, b) = inputs([-2, -1, 10, 20]);
        assert!(check(0, &[0, 1, 2, 3], &p, &goal(&a, &b, true, -1, false)).is_ok());
        assert!(check(0, &[0, 1, 2, 3], &p, &goal(&a, &b, true, -2, true)).is_ok());
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/integer_division_bounds/tests.rs");
    }
}
