//! Explicit multiplication order from the stated order and factor sign.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn try_multiply_order_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_multiply_order_using");
        use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};
        let is_product = |term: &SharedIntegerTerm| {
            matches!(term.node(), IntegerNode::Binary(IntOp::Multiply, ..))
        };
        let Some((left, right)) = input
            .goal()
            .and_then(integer_composition::integer_less_equal_parts)
        else {
            return Ok(None);
        };
        let (left, right) = (&left, &right);
        if !is_product(left) && !is_product(right) {
            return Ok(None);
        }
        let mut orders = Vec::new();
        for source in premises {
            let observed = observed_native_surface_comparison(&source.kernel, &source.spelling);
            let Some(canonical) = integer_composition::canonical_surface(&observed) else {
                continue;
            };
            let Some((a, ComparisonOperator::LessEqual, b)) =
                integer_surface_ordered_parts(&canonical)
            else {
                continue;
            };
            for (x, y) in integer_composition::less_equal_readings(&source.kernel) {
                orders.push((source, a.clone(), b.clone(), x, y));
            }
        }
        for (sign, sa, sb, x, y) in &orders {
            let (factor, written, negative) = if x.as_constant().is_some_and(Zero::is_zero) {
                (y, sb, false)
            } else if y.as_constant().is_some_and(Zero::is_zero) {
                (x, sa, true)
            } else {
                continue;
            };
            for (order, a, b, ka, kb) in &orders {
                check_verification_deadline()?;
                let (first, second) = if negative { (kb, ka) } else { (ka, kb) };
                let product = SharedIntegerTerm::multiply;
                let l = product(first, factor);
                let r = product(second, factor);
                if (left != &l && left != &product(factor, first))
                    || (right != &r && right != &product(factor, second))
                {
                    continue;
                }
                let mut proof = input.clone();
                for (source, actual, canonical) in [
                    (if negative { b } else { a }, left, &l),
                    (if negative { a } else { b }, right, &r),
                ] {
                    if actual == canonical {
                        continue;
                    }
                    let equality = SyntaxProposition::Comparison {
                        left: SyntaxTerm::Multiply(
                            Box::new(source.clone()),
                            Box::new(written.clone()),
                        ),
                        operator: ComparisonOperator::Equal,
                        right: SyntaxTerm::Multiply(
                            Box::new(written.clone()),
                            Box::new(source.clone()),
                        ),
                    };
                    let claim = CitedPremise::integer_relation(
                        Op::Equal,
                        canonical.clone(),
                        actual.clone(),
                    );
                    let scope = proof.driver().open_have_kernel(claim, equality)?;
                    let Some((joined, _)) = Self::try_prove_by_theorem(
                        scope,
                        TheoremApplication {
                            name: "click::integer::multiply_commutative".into(),
                            arguments: vec![source.clone(), written.clone()].into(),
                        },
                        &[],
                    )?
                    else {
                        return Ok(None);
                    };
                    proof = joined;
                }
                let proof = proof.driver().apply_cited_planned_theorem(
                    TheoremApplication {
                        name: format!(
                            "click::integer::multiply_order_{}",
                            if negative {
                                "nonpositive"
                            } else {
                                "nonnegative"
                            }
                        ),
                        arguments: vec![a.clone(), b.clone(), written.clone()].into(),
                    },
                    &[(*order).clone(), (*sign).clone()],
                )?;
                return Ok(Some(if proof.focused_discharged() {
                    proof
                } else {
                    proof.driver().apply_step(ProofStep::CloseByFact)?
                }));
            }
        }
        Ok(None)
    }
}
