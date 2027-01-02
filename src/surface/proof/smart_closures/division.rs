//! Retained Integer quotient/remainder proofs from selected scalar bounds.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};

use super::integer_composition::{
    Step, add, literal as c, multiply as mul, negate as neg, quotient, relation, remainder,
    subtract as sub,
};

fn lit(n: i64) -> Operand {
    c(&BigInt::from(n))
}
fn le(a: Operand, b: Operand) -> CitedPremise {
    relation(&a, Op::LessEqual, &b)
}
fn eq(a: Operand, b: Operand) -> CitedPremise {
    relation(&a, Op::Equal, &b)
}
fn ne(a: Operand, b: Operand) -> CitedPremise {
    relation(&a, Op::NotEqual, &b)
}
fn operation(n: Operand, d: Operand, rem: bool) -> Operand {
    if rem { remainder(n, d) } else { quotient(n, d) }
}
fn apply(law: &'static str, arguments: Vec<Operand>, premises: Vec<CitedPremise>) -> Step {
    Step::Apply {
        law,
        arguments,
        premises,
    }
}
fn known(steps: &mut Vec<Step>, claim: CitedPremise) {
    steps.push(Step::Have(Box::new(claim), vec![Step::Close]));
}
fn proved(
    steps: &mut Vec<Step>,
    claim: CitedPremise,
    name: &'static str,
    args: Vec<Operand>,
    premises: Vec<CitedPremise>,
) {
    steps.push(Step::Have(
        Box::new(claim),
        vec![apply(name, args, premises)],
    ));
}
fn trans(steps: &mut Vec<Step>, a: Operand, b: Operand, c: Operand) {
    proved(
        steps,
        le(a.clone(), c.clone()),
        "le_trans",
        vec![a.clone(), b.clone(), c.clone()],
        vec![le(a, b.clone()), le(b, c)],
    );
}
type Endpoint = (BigInt, CitedPremise, Operand);

fn positive_interval(
    n: Operand,
    d: Operand,
    ends: &[Endpoint; 4],
    target: &BigInt,
    lower: bool,
    rem: bool,
) -> Option<Vec<Step>> {
    let mut steps = Vec::new();
    let (lo_n, hi_n, lo_d, hi_d) = (&ends[0].0, &ends[1].0, &ends[2].0, &ends[3].0);
    let ps = |i: usize| ends[i].1.clone();
    let pos = le(lit(1), d.clone());
    let nz = ne(d.clone(), lit(0));
    known(&mut steps, le(lit(1), c(lo_d)));
    // Use the selected range to prove the domain; never borrow an ambient guard.
    proved(
        &mut steps,
        pos.clone(),
        "le_trans",
        vec![lit(1), c(lo_d), d.clone()],
        vec![le(lit(1), c(lo_d)), ps(2)],
    );
    proved(
        &mut steps,
        nz.clone(),
        "ne_zero_of_one_le",
        vec![d.clone()],
        vec![pos.clone()],
    );
    let t = c(target);
    let domain = vec![nz.clone(), pos.clone()];
    if !rem {
        let rounded = if lower {
            target <= &BigInt::zero()
        } else {
            target >= &BigInt::zero()
        };
        let i = if lower { 0 } else { 1 };
        let j = if rounded { 2 } else { 3 };
        let endpoint = &ends[j].0;
        let mut threshold = target * endpoint;
        if rounded {
            if lower {
                threshold -= endpoint - 1;
            } else {
                threshold += endpoint - 1;
            }
        }
        if if lower {
            threshold > *lo_n
        } else {
            *hi_n > threshold
        } {
            return None;
        }
        let e = c(endpoint);
        let product = mul(t.clone(), e.clone());
        let threshold_expr = if rounded {
            if lower {
                sub(product, sub(e.clone(), lit(1)))
            } else {
                add(product, sub(e.clone(), lit(1)))
            }
        } else {
            product
        };
        let numeric = if lower {
            le(threshold_expr, c(lo_n))
        } else {
            le(c(hi_n), threshold_expr)
        };
        known(&mut steps, numeric.clone());
        let sign = if (lower && rounded) || (!lower && !rounded) {
            le(t.clone(), lit(0))
        } else {
            le(lit(0), t.clone())
        };
        known(&mut steps, sign.clone());
        let name = match (lower, rounded) {
            (true, true) => "quotient_lower_interval_nonpositive",
            (true, false) => "quotient_lower_interval_positive",
            (false, true) => "quotient_upper_interval_nonnegative",
            (false, false) => "quotient_upper_interval_negative",
        };
        let mut cited = domain;
        cited.extend([sign, ps(j), ps(i), numeric]);
        steps.push(apply(name, vec![n, d, c(&ends[i].0), e, t], cited));
    } else {
        let min_d = lo_d;
        let small = lo_n.abs().max(hi_n.abs()) < *min_d;
        if small {
            if if lower { target > lo_n } else { hi_n > target } {
                return None;
            }
            let small_lo = le(sub(lit(1), c(min_d)), c(lo_n));
            let small_hi = le(c(hi_n), sub(c(min_d), lit(1)));
            known(&mut steps, small_lo.clone());
            known(&mut steps, small_hi.clone());
            let r = operation(n.clone(), d.clone(), true);
            let equality = eq(r.clone(), n.clone());
            let mut cited = domain;
            cited.extend([ps(2), ps(0), ps(1), small_lo, small_hi]);
            proved(
                &mut steps,
                equality.clone(),
                "small_remainder_interval",
                vec![n.clone(), d, c(lo_n), c(hi_n), c(min_d)],
                cited,
            );
            if lower {
                known(&mut steps, le(t.clone(), c(lo_n)));
                trans(&mut steps, t.clone(), c(lo_n), n.clone());
                steps.push(apply(
                    "le_substitute",
                    vec![t.clone(), n.clone(), t.clone(), r.clone()],
                    vec![le(t.clone(), n), eq(t.clone(), t), equality],
                ));
            } else {
                known(&mut steps, le(c(hi_n), t.clone()));
                trans(&mut steps, n.clone(), c(hi_n), t.clone());
                steps.push(apply(
                    "le_substitute",
                    vec![n.clone(), t.clone(), r, t.clone()],
                    vec![le(n, t.clone()), equality, eq(t.clone(), t)],
                ));
            }
        } else {
            let dividend = if lower {
                target <= lo_n && target <= &BigInt::zero()
            } else {
                hi_n <= target && &BigInt::zero() <= target
            };
            if dividend {
                let i = if lower { 0 } else { 1 };
                let numeric = if lower {
                    le(t.clone(), c(lo_n))
                } else {
                    le(c(hi_n), t.clone())
                };
                let sign = if lower {
                    le(t.clone(), lit(0))
                } else {
                    le(lit(0), t.clone())
                };
                known(&mut steps, numeric.clone());
                known(&mut steps, sign.clone());
                let mut cited = domain;
                cited.extend([ps(i), numeric, sign]);
                steps.push(apply(
                    if lower {
                        "remainder_lower_from_dividend"
                    } else {
                        "remainder_upper_from_dividend"
                    },
                    vec![n, d, c(&ends[i].0), t],
                    cited,
                ));
            } else {
                let endpoint: BigInt = hi_d - 1;
                if if lower {
                    target > &(-endpoint.clone())
                } else {
                    &endpoint > target
                } {
                    return None;
                }
                let numeric = if lower {
                    le(t.clone(), sub(lit(1), c(hi_d)))
                } else {
                    le(sub(c(hi_d), lit(1)), t.clone())
                };
                known(&mut steps, numeric.clone());
                let mut cited = domain;
                cited.extend([ps(3), numeric]);
                steps.push(apply(
                    if lower {
                        "remainder_lower_from_divisor"
                    } else {
                        "remainder_upper_from_divisor"
                    },
                    vec![n, d, c(hi_d), t],
                    cited,
                ));
            }
        }
    }
    Some(steps)
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn try_division_bound_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_division_bound_using");
        fn has_division(p: &Proposition) -> bool {
            match p {
                Proposition::Not(p) => has_division(p),
                p if let Some((
                    Op::LessEqual | Op::GreaterEqual | Op::LessThan | Op::GreaterThan,
                    [a, b],
                    _,
                )) = p.written_integer_comparison() =>
                {
                    [a, b].iter().any(|x| {
                        matches!(
                            x.node(),
                            IntegerNode::Binary(
                                IntOp::TruncatingQuotient | IntOp::TruncatingRemainder,
                                ..
                            )
                        )
                    })
                }
                _ => false,
            }
        }
        if !input.goal().is_some_and(has_division) {
            return Ok(None);
        }
        let Some((left, right)) = input
            .goal()
            .and_then(integer_composition::integer_less_equal_parts)
        else {
            return Ok(None);
        };
        let (left, right) = (&left, &right);
        let get = |x: &SharedIntegerTerm| match x.node() {
            IntegerNode::Binary(IntOp::TruncatingQuotient, n, d) => Some((n, d, false)),
            IntegerNode::Binary(IntOp::TruncatingRemainder, n, d) => Some((n, d, true)),
            _ => None,
        };
        let (n, d, rem, target, lower) = if let Some((n, d, r)) = get(left) {
            (n, d, r, right, false)
        } else if let Some((n, d, r)) = get(right) {
            (n, d, r, left, true)
        } else {
            return Ok(None);
        };
        let mut sources = Vec::new();
        for premise in premises {
            // The cited fact may raise as a native comparison. Keep its source
            // for citation, but pass Integer observations to the division laws.
            let source = &premise.spelling;
            let observed = observed_native_surface_comparison(&premise.kernel, source);
            let Some(written) = integer_composition::canonical_surface(&observed) else {
                continue;
            };
            let Some((wa, ComparisonOperator::LessEqual, wb)) =
                integer_surface_ordered_parts(&written)
            else {
                continue;
            };
            for (a, b) in integer_composition::less_equal_readings(&premise.kernel) {
                sources.push((
                    premise.clone(),
                    Operand {
                        term: a,
                        surface: wa.clone(),
                    },
                    Operand {
                        term: b,
                        surface: wb.clone(),
                    },
                ));
            }
        }
        let mut operands = ArithmeticOperands::new(input);
        let mut steps = Vec::new();
        // The two-premise positive-divisor rule also supports symbolic bounds.
        if !rem {
            for (positive, one, wd) in &sources {
                if one.term.as_constant().is_none_or(|v| !v.is_one()) || wd.term != d {
                    continue;
                }
                let product = SharedIntegerTerm::multiply(target, &d);
                for (scaled, wa, wb) in &sources {
                    if if lower {
                        wa.term != product || wb.term != n
                    } else {
                        wa.term != n || wb.term != product
                    } {
                        continue;
                    }
                    let wn = if lower { wb } else { wa };
                    let Some(written_target) = operands.get(target).cloned() else {
                        continue;
                    };
                    let nz = ne(wd.clone(), lit(0));
                    proved(
                        &mut steps,
                        nz.clone(),
                        "ne_zero_of_one_le",
                        vec![wd.clone()],
                        vec![positive.clone()],
                    );
                    steps.push(apply(
                        if lower {
                            "positive_divisor_quotient_lower"
                        } else {
                            "positive_divisor_quotient_upper"
                        },
                        vec![wn.clone(), wd.clone(), written_target],
                        vec![nz, positive.clone(), scaled.clone()],
                    ));
                    return Self::apply_division_steps(input, steps).map(Some);
                }
            }
        }
        let Some(target) = target.as_constant() else {
            return Ok(None);
        };
        let mut selected: [Option<Endpoint>; 4] = std::array::from_fn(|_| None);
        for (source, a, b) in &sources {
            for (i, operand) in [&n, &d].iter().enumerate() {
                for (upper, bounded, endpoint) in [(false, b, a), (true, a, b)] {
                    if !bounded
                        .term
                        .value_reading_or_self()
                        .same_node(&operand.value_reading_or_self())
                    {
                        continue;
                    }
                    let Some(value) = endpoint.term.as_constant() else {
                        continue;
                    };
                    let j = i * 2 + usize::from(upper);
                    if selected[j]
                        .as_ref()
                        .is_none_or(|(old, _, _)| if upper { value < old } else { value > old })
                    {
                        selected[j] = Some((value.clone(), source.clone(), bounded.clone()));
                    }
                }
            }
        }
        let [Some(e0), Some(e1), Some(e2), Some(e3)] = selected else {
            return Ok(None);
        };
        if e0.0 > e1.0 || e2.0 > e3.0 || (e2.0 <= BigInt::zero() && e3.0 >= BigInt::zero()) {
            return Ok(None);
        }
        // Charge exact threshold arithmetic before computing it.
        let bits = |n: &BigInt| {
            usize::try_from(n.bits())
                .unwrap_or(usize::MAX)
                .saturating_add(1)
        };
        let work = bits(target)
            .saturating_mul(bits(&e2.0).max(bits(&e3.0)))
            .saturating_add(bits(&e0.0) + bits(&e1.0));
        if crate::instrumentation::deadline_exceeded_with_work(work) {
            return Ok(None);
        }
        let wn = e0.2.clone();
        let wd = e2.2.clone();
        if e2.0 > BigInt::zero() {
            let ends = [e0, e1, e2, e3];
            let Some(p) = positive_interval(wn, wd, &ends, target, lower, rem) else {
                return Ok(None);
            };
            steps.extend(p);
        } else {
            let nd = neg(wd.clone());
            let nz = ne(wd.clone(), lit(0));
            known(&mut steps, le(c(&e3.0), lit(-1)));
            proved(
                &mut steps,
                le(wd.clone(), lit(-1)),
                "le_trans",
                vec![wd.clone(), c(&e3.0), lit(-1)],
                vec![e3.1.clone(), le(c(&e3.0), lit(-1))],
            );
            proved(
                &mut steps,
                nz.clone(),
                "ne_zero_of_le_neg_one",
                vec![wd.clone()],
                vec![le(wd.clone(), lit(-1))],
            );
            let mut transformed = Vec::new();
            for (e, lo) in [(&e3, true), (&e2, false)] {
                let v = -e.0.clone();
                let original = neg(c(&e.0));
                let value = c(&v);
                let raw = if lo {
                    le(original.clone(), nd.clone())
                } else {
                    le(nd.clone(), original.clone())
                };
                let args = if lo {
                    vec![wd.clone(), c(&e.0)]
                } else {
                    vec![c(&e.0), wd.clone()]
                };
                proved(
                    &mut steps,
                    raw.clone(),
                    "negate_order",
                    args,
                    vec![e.1.clone()],
                );
                let equality = eq(value.clone(), original.clone());
                known(&mut steps, equality.clone());
                let named = if lo {
                    le(value.clone(), nd.clone())
                } else {
                    le(nd.clone(), value.clone())
                };
                let args = if lo {
                    vec![original.clone(), nd.clone(), value.clone(), nd.clone()]
                } else {
                    vec![nd.clone(), original.clone(), nd.clone(), value.clone()]
                };
                proved(
                    &mut steps,
                    named.clone(),
                    "le_substitute",
                    args,
                    vec![raw, equality, eq(nd.clone(), nd.clone())],
                );
                transformed.push((v, named, nd.clone()));
            }
            let ends = [e0, e1, transformed.remove(0), transformed.remove(0)];
            known(&mut steps, le(lit(1), c(&ends[2].0)));
            proved(
                &mut steps,
                le(lit(1), nd.clone()),
                "le_trans",
                vec![lit(1), c(&ends[2].0), nd.clone()],
                vec![le(lit(1), c(&ends[2].0)), ends[2].1.clone()],
            );
            let negative_nonzero = ne(nd.clone(), lit(0));
            proved(
                &mut steps,
                negative_nonzero.clone(),
                "ne_zero_of_one_le",
                vec![nd.clone()],
                vec![le(lit(1), nd.clone())],
            );
            let transformed_target = if rem { target.clone() } else { -target };
            let transformed_lower = if rem { lower } else { !lower };
            let Some(p) = positive_interval(
                wn.clone(),
                nd.clone(),
                &ends,
                &transformed_target,
                transformed_lower,
                rem,
            ) else {
                return Ok(None);
            };
            let original = operation(wn.clone(), wd.clone(), rem);
            let changed = operation(wn.clone(), nd.clone(), rem);
            let t = c(target);
            let tt = c(&transformed_target);
            let positive_goal = if transformed_lower {
                le(tt.clone(), changed.clone())
            } else {
                le(changed.clone(), tt.clone())
            };
            steps.push(Step::Have(Box::new(positive_goal.clone()), p));
            let equality = eq(
                original.clone(),
                if rem {
                    changed.clone()
                } else {
                    neg(changed.clone())
                },
            );
            proved(
                &mut steps,
                equality.clone(),
                if rem {
                    "remainder_negate_divisor"
                } else {
                    "quotient_negate_divisor"
                },
                vec![wn, wd],
                vec![nz, negative_nonzero],
            );
            if rem {
                let args = if lower {
                    vec![t.clone(), changed.clone(), t.clone(), original]
                } else {
                    vec![changed.clone(), t.clone(), original, t.clone()]
                };
                steps.push(apply(
                    "le_substitute",
                    args,
                    vec![positive_goal, equality, eq(t.clone(), t)],
                ));
            } else {
                let double = neg(tt.clone());
                let negq = neg(changed.clone());
                let reversed = if lower {
                    le(double.clone(), negq.clone())
                } else {
                    le(negq.clone(), double.clone())
                };
                let args = if transformed_lower {
                    vec![tt.clone(), changed]
                } else {
                    vec![changed, tt.clone()]
                };
                proved(
                    &mut steps,
                    reversed.clone(),
                    "negate_order",
                    args,
                    vec![positive_goal],
                );
                let double_eq = eq(t.clone(), double.clone());
                known(&mut steps, double_eq.clone());
                let args = if lower {
                    vec![double, negq, t, original]
                } else {
                    vec![negq, double, original, t]
                };
                steps.push(apply(
                    "le_substitute",
                    args,
                    vec![reversed, equality, double_eq],
                ));
            }
        }
        Self::apply_division_steps(input, steps).map(Some)
    }

    fn apply_division_steps(input: &Proof<'a>, steps: Vec<Step>) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_division_steps");
        let mut proof = input.clone();
        for mut step in steps {
            // A transformed divisor can be introduced partway through a
            // proof. Cite its nonzero condition only on laws that use it.
            let mut pending = vec![&mut step];
            while let Some(current) = pending.pop() {
                match current {
                    Step::Have(_, body) => pending.extend(body.iter_mut().rev()),
                    Step::Apply {
                        arguments,
                        premises,
                        ..
                    } => {
                        let operands = arguments
                            .iter()
                            .map(|a| (a.term.clone(), &a.surface))
                            .collect();
                        for guard in integer_composition::operand_domains(operands)? {
                            if matches!(
                                guard.kernel.written_integer_comparison(),
                                Some((Op::NotEqual, _, true))
                            ) && !premises.iter().any(|p| p.kernel == guard.kernel)
                            {
                                premises.push(guard);
                            }
                        }
                    }
                    Step::Close | Step::Both(_) => {}
                }
            }
            proof = integer_composition::run_scope(&proof, step, &[])?;
        }
        if proof.focused_discharged() {
            Ok(proof)
        } else {
            proof.driver().apply_step(ProofStep::CloseByFact)
        }
    }
}
