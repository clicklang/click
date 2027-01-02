//! Ordinary proofs of products and quotients from selected floating-point bounds.
use super::super::surface_certificates::surface_strict_parts;
use super::*;
use crate::kernel::proof::arithmetic_special::{
    FloatBoundWeakening, float_corner_bound_weakening, float_positive_product_bound,
    float_square_bound, float_zero_product_from_bounds, tighter_float_interval_bound,
};
use crate::kernel::{FloatBinaryOperator, KernelFloatType};

use crate::kernel::{ComparisonOperator as FloatOrder, FloatOperandView, KernelTerm};

/// Keep the actual operand of the ordered comparison. Its spelling can
/// hide a cast, a literal carrier, a saved read or a reversed comparison.
#[derive(Clone, Debug)]
pub(super) struct FloatOperand {
    format: KernelFloatType,
    root: KernelTerm,
    pub(super) spelling: SyntaxTerm,
}

impl FloatOperand {
    pub(super) fn ordered(
        source: &CitedPremise,
        format: KernelFloatType,
    ) -> Option<(Self, Self, bool)> {
        let Proposition::ConditionIs(condition, true) = &source.kernel else {
            return None;
        };
        let (width, op, [left, right]) = condition.operand_view().float_comparison()?;
        if width != format {
            return None;
        }
        use crate::kernel::ComparisonOperator::*;
        let (left, right, strict) = match op {
            LessEqual | LessThan => (left, right, op == LessThan),
            GreaterEqual | GreaterThan => (right, left, op == GreaterThan),
            _ => return None,
        };
        let comparison = surface_comparison_with_anchored_operands(&source.spelling);
        let (a, b) = if strict {
            surface_strict_parts(&comparison)?
        } else {
            surface_nonstrict_parts(&comparison)?
        };
        let operand = |FloatOperandView::Shared(root): FloatOperandView<'_>, spelling| Self {
            format,
            root: root.clone(),
            spelling,
        };
        Some((operand(left, a), operand(right, b), strict))
    }

    pub(super) fn literal(format: KernelFloatType, bits: u64) -> Self {
        Self {
            format,
            root: format.literal_from_bits(bits),
            spelling: SyntaxTerm::ProgramExpression(match format {
                KernelFloatType::Float32 => {
                    crate::kernel::program_expression::float32_literal(bits as u32)
                }
                KernelFloatType::Float64 => {
                    crate::kernel::program_expression::float64_literal(bits)
                }
            }),
        }
    }

    fn condition(root: KernelTerm, spelling: SyntaxProposition) -> CitedPremise {
        CitedPremise {
            kernel: Proposition::condition_is(
                StoredConditionTerm::from_root(root)
                    .expect("a floating-point predicate is Boolean"),
                true,
            ),
            spelling,
        }
    }

    pub(super) fn finite(&self) -> CitedPremise {
        Self::condition(
            KernelTerm::float_classify(
                self.format,
                crate::kernel::FloatClassification::Finite,
                self.root.clone(),
            )
            .expect("operand has the selected float width"),
            SyntaxProposition::FloatClassification {
                expression: self.spelling.clone(),
                classification: syntax::CFloatClassification::Finite,
            },
        )
    }

    pub(super) fn compare(&self, operator: FloatOrder, other: &Self) -> CitedPremise {
        let spelling = super::super::surface_synthesis::surface_float_comparison(
            operator,
            self.spelling.clone(),
            other.spelling.clone(),
        );
        Self::condition(
            KernelTerm::float_compare(
                self.format,
                operator,
                [self.root.clone(), other.root.clone()],
            )
            .expect("operands have the selected float width"),
            spelling,
        )
    }

    pub(super) fn less(&self, right: &Self) -> CitedPremise {
        self.compare(FloatOrder::LessThan, right)
    }

    pub(super) fn at_most(&self, right: &Self) -> CitedPremise {
        self.compare(FloatOrder::LessEqual, right)
    }

    fn corner(&self, operator: FloatBinaryOperator, right: &Self) -> Self {
        let (a, b) = (
            Box::new(self.spelling.clone()),
            Box::new(right.spelling.clone()),
        );
        Self {
            format: self.format,
            root: KernelTerm::float_binary(
                self.format,
                operator,
                [self.root.clone(), right.root.clone()],
            )
            .expect("corner operands have the selected float width"),
            spelling: match operator {
                FloatBinaryOperator::Multiply => SyntaxTerm::Multiply(a, b),
                FloatBinaryOperator::Divide => SyntaxTerm::Divide(a, b),
                _ => unreachable!("finite product or quotient"),
            },
        }
    }
}

fn corner_order(
    operator: FloatBinaryOperator,
    plan: &FloatBoundWeakening,
    left: &FloatOperand,
    right: &FloatOperand,
) -> CitedPremise {
    let corner = left.corner(operator, right);
    let bound = FloatOperand::literal(plan.format, plan.actual_endpoint);
    if plan.lower {
        bound.at_most(&corner)
    } else {
        corner.at_most(&bound)
    }
}

type ResolvedIntervalBound = (CitedPremise, (FloatOperand, FloatOperand));

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(super) fn resolve_float_interval_bound(
        input: &Proof<'a>,
        bound: &Proposition,
        introduced_facts: &[CitedPremise],
    ) -> Option<CitedPremise> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("resolve_float_interval_bound");
        Self::resolve_solve_premises_unmeasured(
            input,
            std::slice::from_ref(bound),
            introduced_facts,
        )
        .and_then(|mut pairs| {
            pairs
                .pop()
                .map(|(kernel, spelling)| CitedPremise { kernel, spelling })
        })
        .or_else(|| {
            input
                .structural_proposition_candidate(bound)
                .map(|spelling| CitedPremise {
                    kernel: bound.clone(),
                    spelling,
                })
        })
    }

    fn prepare_float_interval_bounds<const N: usize>(
        input: &Proof<'a>,
        format: KernelFloatType,
        bounds: &[Proposition; N],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<(Proof<'a>, [ResolvedIntervalBound; N])>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prepare_float_interval_bounds");
        let mut proof = input.clone();
        let mut resolved = Vec::with_capacity(N);
        for bound in bounds {
            let citation = if let Some(tighter) = tighter_float_interval_bound(bound) {
                let Some((retained, citation)) =
                    Self::retain_float_adjacent_bound(&proof, &tighter)?
                else {
                    return Ok(None);
                };
                proof = retained;
                citation
            } else {
                let Some(citation) =
                    Self::resolve_float_interval_bound(&proof, bound, introduced_facts)
                else {
                    return Ok(None);
                };
                citation
            };
            let Some((retained, premise, left, right)) =
                Self::prepare_float_bound(&proof, format, citation)?
            else {
                return Ok(None);
            };
            proof = retained;
            resolved.push((premise, (left, right)));
        }
        Ok(Some((
            proof,
            resolved.try_into().expect("one proof per interval bound"),
        )))
    }

    pub(super) fn try_apply_float_interval_bound(
        input: &Proof<'a>,
        plan: &FloatBoundWeakening,
        name: &str,
        arguments: Vec<SyntaxTerm>,
        premises: Vec<CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_apply_float_interval_bound");
        let application = TheoremApplication {
            name: format!("click::float_order::{name}"),
            arguments: arguments.into(),
        };
        Self::try_intermediate_float_bound(input, plan, Some((application, premises)))
    }

    pub(in crate::surface::proof) fn try_rounded_integer_cast(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_rounded_integer_cast");
        use crate::kernel::proof::arithmetic_special::rounded_integer_cast_plan;
        let Some((plan, endpoint, strict)) = rounded_integer_cast_plan(source, goal) else {
            return Ok(None);
        };
        let comparison = surface_comparison_with_anchored_operands(source_surface);
        let parts = if strict {
            surface_strict_parts(&comparison)
        } else {
            surface_nonstrict_parts(&comparison)
        };
        let Some((left, right)) = parts else {
            return Ok(None);
        };
        let value = if plan.lower { right } else { left };
        let value = super::super::wide_arithmetic::observed(&value).unwrap_or(value);
        let Proposition::ConditionIs(condition, truth) = source else {
            return Ok(None);
        };
        let Some(ordered_source) =
            crate::kernel::machine_integer::comparison::comparison_field_view(
                condition.producer_view(),
                *truth,
            )
        else {
            return Ok(None);
        };
        let source_type = endpoint.format();
        let Some(observation) = Operand::observe(
            ordered_source.operands[usize::from(plan.lower)].operand_view(),
            source_type,
            &value,
        ) else {
            return Ok(None);
        };
        let native_endpoint = SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::checked_integer_literal(endpoint),
        );
        let endpoint = endpoint.to_integer();
        let ordered = |n: &BigInt| {
            let mut edge = integer_composition::literal(n);
            edge.surface = super::super::surface_synthesis::integer_typed_expression(
                surface_signed_integer_literal(n),
            );
            if plan.lower {
                [edge, observation.clone()]
            } else {
                [observation.clone(), edge]
            }
        };
        let [left, right] = ordered(&endpoint);
        let inclusive = integer_composition::less_equal(&left, &right);
        let Some(mut scope) = attempt::candidate_outcome(
            input
                .driver()
                .open_have_kernel(inclusive.kernel, inclusive.spelling),
        )?
        else {
            return Ok(None);
        };
        if strict && !scope.is_complete() {
            let (original, law) = if plan.lower {
                (endpoint - 1, "add_one_le_of_lt")
            } else {
                (endpoint + 1, "le_sub_one_of_lt")
            };
            let [left, right] = ordered(&original);
            let strict = integer_composition::relation(
                &left,
                crate::kernel::IntegerComparisonOperator::LessThan,
                &right,
            );
            let Some((body, strict)) =
                attempt::candidate_outcome(scope.body().driver().have_by_fact(strict))?
            else {
                return Ok(None);
            };
            let (law, premises) =
                integer_composition::integer_law(law, vec![left, right], vec![strict]);
            let Some(body) = attempt::candidate_outcome(
                body.driver().apply_cited_planned_theorem(law, &premises),
            )?
            else {
                return Ok(None);
            };
            scope = scope.driver().with_checked_body(body);
        }
        if !scope.is_complete() {
            let Some(closed) =
                attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
            else {
                return Ok(None);
            };
            scope = closed;
        }
        let (proof, inclusive) = scope.join_cited()?;
        let arguments = if plan.lower {
            vec![native_endpoint, value]
        } else {
            vec![value, native_endpoint]
        };
        Self::try_apply_float_interval_bound(
            &proof,
            &plan,
            &format!(
                "{}_to_{}_le",
                source_type.name(),
                match plan.format {
                    KernelFloatType::Float32 => "float32",
                    KernelFloatType::Float64 => "float64",
                }
            ),
            arguments,
            vec![inclusive],
        )
    }

    pub(super) fn try_float_finite_interval(
        input: &Proof<'a>,
        goal: &Proposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_finite_interval");
        let Some((format, bounds)) =
            crate::kernel::proof::arithmetic_special::float_finite_interval(goal)
        else {
            return Ok(None);
        };
        let Some((proof, premises)) =
            Self::establish_arithmetic_bounds(input, &bounds, introduced_facts)?
        else {
            return Ok(None);
        };
        let [lower, upper] = premises.as_slice() else {
            unreachable!("both finite endpoints were established");
        };
        let (Some((lo, x, false)), Some((_, hi, false))) = (
            FloatOperand::ordered(lower, format),
            FloatOperand::ordered(upper, format),
        ) else {
            return Ok(None);
        };
        let name = match format {
            KernelFloatType::Float32 => "click::float_order::float32_finite_between",
            KernelFloatType::Float64 => "click::float_order::float64_finite_between",
        };
        let application = TheoremApplication {
            name: name.into(),
            arguments: vec![x.spelling, lo.spelling.clone(), hi.spelling.clone()].into(),
        };
        Self::apply_discovered_theorem(
            &proof,
            application,
            None,
            &[lower.clone(), upper.clone(), lo.finite(), hi.finite()],
        )
    }

    pub(in crate::surface::proof) fn try_float_zero_product_bound(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition; 2],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_zero_product_bound");
        let Some((format, classification)) = float_zero_product_from_bounds(goal, bounds) else {
            return Ok(None);
        };
        let Some((proof, [(first, (lo, x)), (second, (_, hi))])) =
            Self::prepare_float_interval_bounds(input, format, bounds, introduced_facts)?
        else {
            return Ok(None);
        };
        let Some(finite_x) = input.structural_proposition_candidate(&classification) else {
            return Ok(None);
        };
        let premises = vec![first, second, lo.finite(), hi.finite()];
        let name = match format {
            KernelFloatType::Float32 => "float32_finite_between",
            KernelFloatType::Float64 => "float64_finite_between",
        };
        let application = TheoremApplication {
            name: format!("click::float_order::{name}"),
            arguments: vec![x.spelling, lo.spelling, hi.spelling].into(),
        };
        let claim = CitedPremise {
            kernel: classification,
            spelling: finite_x,
        };
        let Some((proof, _)) = attempt::candidate_outcome(prove_generated_claim(
            &proof,
            claim,
            Some((application, premises)),
        ))?
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    pub(in crate::surface::proof) fn try_float_square_bound(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition; 2],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_square_bound");
        let Some((plan, upper)) = float_square_bound(goal, bounds) else {
            return Ok(None);
        };
        let Some((proof, [(first, (lo, x)), (second, (_, hi))])) =
            Self::prepare_float_interval_bounds(input, plan.format, bounds, introduced_facts)?
        else {
            return Ok(None);
        };
        let upper = FloatOperand::literal(plan.format, upper);
        let square_bound = |endpoint: &FloatOperand| {
            endpoint
                .corner(FloatBinaryOperator::Multiply, endpoint)
                .at_most(&upper)
        };
        let premises = vec![
            first,
            second,
            lo.finite(),
            hi.finite(),
            square_bound(&lo),
            square_bound(&hi),
        ];
        let name = match plan.format {
            KernelFloatType::Float32 => "float32_square_interval",
            KernelFloatType::Float64 => "float64_square_interval",
        };
        Self::try_apply_float_interval_bound(
            &proof,
            &plan,
            name,
            vec![x.spelling, lo.spelling, hi.spelling, upper.spelling],
            premises,
        )
    }

    pub(in crate::surface::proof) fn try_positive_float_product_bound(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition; 2],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_positive_float_product_bound");
        let Some(plan) = float_positive_product_bound(goal, bounds) else {
            return Ok(None);
        };
        let Some((proof, [(first, (a, x)), (second, (b, y))])) =
            Self::prepare_float_interval_bounds(input, plan.format, bounds, introduced_facts)?
        else {
            return Ok(None);
        };
        let zero = FloatOperand::literal(plan.format, 0);
        let premises = vec![
            first,
            second,
            a.finite(),
            b.finite(),
            zero.less(&a),
            zero.less(&b),
        ];
        let name = match plan.format {
            KernelFloatType::Float32 => "float32_positive_product_lower",
            KernelFloatType::Float64 => "float64_positive_product_lower",
        };
        Self::try_apply_float_interval_bound(
            &proof,
            &plan,
            name,
            vec![x.spelling, y.spelling, a.spelling, b.spelling],
            premises,
        )
    }

    pub(in crate::surface::proof) fn try_float_corner_bound(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition; 4],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_corner_bound");
        let Some((plan, operator)) = float_corner_bound_weakening(goal, bounds) else {
            return Ok(None);
        };
        let Some((
            proof,
            [
                (first, (a, x)),
                (second, (b, y)),
                (third, (_, c)),
                (fourth, (_, d)),
            ],
        )) = Self::prepare_float_interval_bounds(input, plan.format, bounds, introduced_facts)?
        else {
            return Ok(None);
        };
        let mut premises = vec![
            first,
            second,
            third,
            fourth,
            a.finite(),
            b.finite(),
            c.finite(),
            d.finite(),
        ];
        use FloatBinaryOperator::{Divide, Multiply};
        let proof = if operator == Divide {
            let zero = FloatOperand::literal(plan.format, 0);
            // Cite the checked disjunction even if the literal order decides it.
            let sign = zero.less(&b).either(d.less(&zero));
            let Some((proof, sign)) =
                attempt::candidate_outcome(proof.driver().have_by_fact(sign))?
            else {
                return Ok(None);
            };
            premises.push(sign);
            proof
        } else {
            proof
        };
        for (left, right) in [(&a, &b), (&a, &d), (&c, &b), (&c, &d)] {
            premises.push(corner_order(operator, &plan, left, right));
        }
        let name = match (operator, plan.format, plan.lower) {
            (Multiply, KernelFloatType::Float32, true) => "float32_product_lower",
            (Multiply, KernelFloatType::Float32, false) => "float32_product_upper",
            (Multiply, KernelFloatType::Float64, true) => "float64_product_lower",
            (Multiply, KernelFloatType::Float64, false) => "float64_product_upper",
            (Divide, KernelFloatType::Float32, true) => "float32_quotient_lower",
            (Divide, KernelFloatType::Float32, false) => "float32_quotient_upper",
            (Divide, KernelFloatType::Float64, true) => "float64_quotient_lower",
            (Divide, KernelFloatType::Float64, false) => "float64_quotient_upper",
            _ => unreachable!("finite product or quotient"),
        };
        let bound = FloatOperand::literal(plan.format, plan.actual_endpoint);
        Self::try_apply_float_interval_bound(
            &proof,
            &plan,
            name,
            vec![
                x.spelling,
                y.spelling,
                a.spelling,
                b.spelling,
                c.spelling,
                d.spelling,
                bound.spelling,
            ],
            premises,
        )
    }

    pub(in crate::surface::proof) fn try_float_reciprocal_bound(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_reciprocal_bound");
        use crate::kernel::proof::arithmetic_special::float_reciprocal_bound_weakening;
        let Some(reciprocal) = float_reciprocal_bound_weakening(source, goal) else {
            return Ok(None);
        };
        let plan = &reciprocal.weakening;
        let source = CitedPremise {
            kernel: source.clone(),
            spelling: source_surface.clone(),
        };
        let Some((left, right, strict)) = FloatOperand::ordered(&source, plan.format) else {
            return Ok(None);
        };
        let (original, divisor) = if reciprocal.divisor_lower_bound {
            (&left, &right)
        } else {
            (&right, &left)
        };
        let float = match plan.format {
            KernelFloatType::Float32 => "float32",
            KernelFloatType::Float64 => "float64",
        };
        let zero = FloatOperand::literal(plan.format, 0);
        let (proof, premise, bound) = if strict {
            let (claim, law, premises, bound) =
                if let Some(bits) = reciprocal.minimum_positive_endpoint {
                    let bound = FloatOperand::literal(plan.format, bits);
                    (
                        bound.at_most(divisor),
                        "strictly_positive_minimum",
                        vec![original.compare(FloatOrder::Equal, &zero), source],
                        bound,
                    )
                } else {
                    (
                        left.at_most(&right),
                        "lt_to_le",
                        vec![source],
                        original.clone(),
                    )
                };
            let application = TheoremApplication {
                name: format!("click::float_order::{float}_{law}"),
                arguments: vec![left.spelling.clone(), right.spelling.clone()].into(),
            };
            let Some((proof, premise)) = attempt::candidate_outcome(prove_generated_claim(
                input,
                claim,
                Some((application, premises)),
            ))?
            else {
                return Ok(None);
            };
            (proof, premise, bound)
        } else {
            (input.clone(), source, original.clone())
        };
        let numerator = FloatOperand::literal(plan.format, reciprocal.numerator);
        let direction = if plan.lower { "lower" } else { "upper" };
        if reciprocal.uses_positive_law {
            let premises = vec![
                numerator.finite(),
                zero.less(&numerator),
                zero.less(&bound),
                premise,
            ];
            return Self::try_apply_float_interval_bound(
                &proof,
                plan,
                &format!("{float}_reciprocal_{direction}"),
                vec![numerator.spelling, divisor.spelling.clone(), bound.spelling],
                premises,
            );
        }
        let sign = zero
            .less(&bound)
            .both(bound.at_most(divisor))
            .either(bound.less(&zero).both(divisor.at_most(&bound)));
        let Some((proof, sign)) = attempt::candidate_outcome(proof.driver().have_by_fact(sign))?
        else {
            return Ok(None);
        };
        let endpoint = FloatOperand::literal(plan.format, plan.actual_endpoint);
        let zero_bound = if plan.lower {
            endpoint.at_most(&zero)
        } else {
            zero.at_most(&endpoint)
        };
        let premises = vec![
            numerator.finite(),
            sign,
            zero_bound,
            corner_order(FloatBinaryOperator::Divide, plan, &numerator, &bound),
        ];
        Self::try_apply_float_interval_bound(
            &proof,
            plan,
            &format!("{float}_bounded_reciprocal_{direction}"),
            vec![
                numerator.spelling,
                divisor.spelling.clone(),
                bound.spelling,
                endpoint.spelling,
            ],
            premises,
        )
    }
}
