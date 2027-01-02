//! Guarded quotient translations through the ordinary truncation library.
use super::*;
use crate::kernel::{
    IntegerComparisonOperator as Op, IntegerNode, IntegerTerm, KernelIntegerOperator as Bin,
    SharedIntegerTerm,
};
use integer_composition::{add, less_equal, literal, multiply, relation};

/// A candidate for n / divisor = x / d + k, in either orientation or
/// summand order. Inspect the checked equality, including the divisor
/// itself, before requesting any spellings for the certificate.
struct Shift {
    numerator: SharedIntegerTerm,
    divisor: SharedIntegerTerm,
    x: SharedIntegerTerm,
    d: SharedIntegerTerm,
    k: SharedIntegerTerm,
}

fn candidates(goal: Option<&Proposition>) -> Vec<Shift> {
    let Some((Op::Equal, [left, right], true)) =
        goal.and_then(Proposition::written_integer_comparison)
    else {
        return Vec::new();
    };
    let mut result = Vec::new();
    for (lhs, rhs) in [(&left, &right), (&right, &left)] {
        let IntegerNode::Binary(Bin::TruncatingQuotient, numerator, divisor) = lhs.node() else {
            continue;
        };
        let IntegerNode::Binary(Bin::Add, a, b) = rhs.node() else {
            continue;
        };
        for (q, k) in [(&a, &b), (&b, &a)] {
            if let IntegerNode::Binary(Bin::TruncatingQuotient, x, d) = q.node() {
                result.push(Shift {
                    numerator: numerator.clone(),
                    divisor: divisor.clone(),
                    x,
                    d,
                    k: k.clone(),
                });
            }
        }
    }
    result
}

fn quotient(n: Operand, d: Operand) -> Operand {
    Operand {
        term: IntegerTerm::TruncatingQuotient(n.term, d.term).into(),
        surface: SyntaxTerm::Call {
            name: "truncating_quotient".into(),
            arguments: vec![n.surface, d.surface].into(),
        },
    }
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn try_quotient_shift_using(
        input: &Proof<'a>,
        selected: Option<&[CitedPremise]>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_quotient_shift_using");
        let mut operands = ArithmeticOperands::new(input);
        for shift in candidates(input.goal()) {
            let Some(value) = shift.d.as_constant().filter(|v| v.is_positive()) else {
                continue;
            };
            if crate::instrumentation::deadline_exceeded_with_work(value.bits() as usize + 1) {
                return Ok(None);
            }
            let Some([numerator, divisor, x, d, k]) = (|| {
                Some([
                    operands.get(&shift.numerator)?.clone(),
                    operands.get(&shift.divisor)?.clone(),
                    operands.get(&shift.x)?.clone(),
                    operands.get(&shift.d)?.clone(),
                    operands.get(&shift.k)?.clone(),
                ])
            })() else {
                continue;
            };
            let d_identity = relation(&divisor, Op::Equal, &d);
            if !crate::kernel::proof::fact_reasoning::computes_leaf(&d_identity.kernel) {
                continue;
            }

            // Plain solve proposes exactly these two guards. A written
            // selection, including an empty one, remains authoritative.
            let zero = literal(&BigInt::zero());
            let nonnegative = [less_equal(&zero, &x), less_equal(&zero, &k)];
            let premises = selected.unwrap_or(&nonnegative);
            if !premises.iter().all(|fact| {
                input
                    .facts()
                    .listed_premise_available(&fact.kernel, &[], false)
            }) {
                continue;
            }
            let facts = crate::kernel::proof::PureFactStore::from_ordered(
                &premises
                    .iter()
                    .map(|p| p.kernel.clone())
                    .collect::<Vec<_>>(),
            );
            let mut proof = input.clone();
            let mut applicable = true;
            for guard in &nonnegative {
                let scope = proof
                    .driver()
                    .open_have_kernel(guard.kernel.clone(), guard.spelling.clone())?;
                proof = if facts.pure_known_available(&guard.kernel)
                    || crate::kernel::proof::fact_reasoning::computes_leaf(&guard.kernel)
                {
                    scope.driver().apply_step(ProofStep::CloseByFact)?.join()?
                } else if let Some(closed) =
                    scope.driver().try_integer_composition_using(premises)?
                {
                    closed.join()?
                } else {
                    applicable = false;
                    break;
                };
            }
            if !applicable {
                continue;
            }
            let mut guards = nonnegative.to_vec();
            for guard in [
                relation(&d, Op::NotEqual, &zero),
                less_equal(&literal(&BigInt::one()), &d),
            ] {
                proof = proof
                    .driver()
                    .open_have_kernel(guard.kernel.clone(), guard.spelling.clone())?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)?
                    .join()?;
                guards.push(guard);
            }
            let n = add(x.clone(), multiply(d.clone(), k.clone()));
            let identity = relation(&numerator, Op::Equal, &n);
            let scope = proof
                .driver()
                .open_have_kernel(identity.kernel.clone(), identity.spelling.clone())?;
            let Some(closed) = scope.driver().try_integer_algebra()? else {
                continue;
            };
            proof = closed.join()?;
            proof = proof
                .driver()
                .open_have_kernel(d_identity.kernel.clone(), d_identity.spelling.clone())?
                .driver()
                .apply_step(ProofStep::CloseByFact)?
                .join()?;
            let shifted = relation(
                &quotient(n, d.clone()),
                Op::Equal,
                &add(quotient(x.clone(), d.clone()), k.clone()),
            );
            let scope = proof
                .driver()
                .open_have_kernel(shifted.kernel.clone(), shifted.spelling.clone())?;
            let law = TheoremApplication {
                name: "click::integer::nonnegative_quotient_shift".into(),
                arguments: vec![x.surface, d.surface, k.surface].into(),
            };
            let Some(mut proof) = Self::try_prove_by_theorem(scope, law, &guards)? else {
                continue;
            };
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
            if let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact) {
                return Ok(Some(closed));
            }
            for cited in [&identity, &d_identity, &shifted] {
                proof = proof.driver().apply_cited_rewrite(cited)?;
            }
            return proof.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        Ok(None)
    }
}
