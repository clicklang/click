//! Discovery adapters over the existing persistent proof.
use super::*;
use crate::surface::proof::smart_closures::{CitedPremise, SelectedFact};
impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Prove the exact result bounds through ordinary Integer laws.
    pub(in crate::surface::proof) fn try_signed_definedness_bounds(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        premises: Vec<CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_definedness_bounds");
        let Some(((_, operands, subtract), [left, right])) =
            search_input.signed_definedness_surface_operation()
        else {
            return Ok(None);
        };
        let format = match width {
            SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
            SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
        };
        let (minimum, maximum) = format.bounds();
        let [a, b] = operands
            .each_ref()
            .map(|value| value.written_operand_view());
        let (Some(x), Some(y)) = (a.observe(format), b.observe(format)) else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        let mut listed = premises;
        for (operand, spelling) in [(a, &left), (b, &right)] {
            if let Some(domain) = CitedPremise::read_domain(operand, format, spelling)
                && !listed.iter().any(|p| p.kernel == domain.kernel)
            {
                let Some(next) = Self::prepare_integer_read_domain(&proof, domain.clone())? else {
                    return Ok(None);
                };
                proof = next;
                listed.push(domain);
            }
        }
        // These are the operands of the kernel query. The written bounds
        // are also the citations used by both subsequent result proofs.
        let observe = |term: &SyntaxTerm| super::super::wide_arithmetic::to_integer(term);
        let (x, y) = (
            crate::kernel::SharedIntegerTerm::from(x),
            crate::kernel::SharedIntegerTerm::from(y),
        );
        let bounds = |value: &crate::kernel::SharedIntegerTerm, spelling: SyntaxTerm| {
            [
                CitedPremise::integer_bound(value, spelling.clone(), minimum.clone(), false),
                CitedPremise::integer_bound(value, spelling, maximum.clone(), true),
            ]
        };
        for range in bounds(&x, observe(&left))
            .into_iter()
            .chain(bounds(&y, observe(&right)))
        {
            let Some(next) = Self::ordinary_integer_fact(
                &proof,
                SelectedFact::Kernel(&range.kernel, &range.spelling),
                &[],
            )?
            else {
                return Ok(None);
            };
            proof = next;
            listed.push(range);
        }
        let (value, expression) = if subtract {
            (
                crate::kernel::IntegerTerm::Subtract(x, y),
                SyntaxTerm::Subtract(Box::new(observe(&left)), Box::new(observe(&right))),
            )
        } else {
            (
                crate::kernel::IntegerTerm::Add(x, y),
                SyntaxTerm::Add(Box::new(observe(&left)), Box::new(observe(&right))),
            )
        };
        for bound in bounds(&value.into(), expression) {
            let Some(next) = Self::ordinary_integer_fact(
                &proof,
                SelectedFact::Kernel(&bound.kernel, &bound.spelling),
                &listed,
            )?
            else {
                return Ok(None);
            };
            proof = next;
        }
        // The operation can be one conjunct of a larger claim. Its
        // bounds alone need not discharge the other conjuncts.
        Ok(
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
                .filter(|closed| closed.focused_discharged()),
        )
    }

    /// `close()` on an `int32` or `int64` definedness goal: cite the constant
    /// bounds the context indexes under each operand.
    pub(in crate::surface::proof) fn try_signed_definedness_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_definedness_closure");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let Some(((width, operands, subtract), [surface_left, surface_right])) =
            search_input.signed_definedness_surface_operation()
        else {
            return Ok(None);
        };
        let [left, right] = operands.each_ref().map(|side| side.operand_view());
        let operands = [(left, &surface_left), (right, &surface_right)];
        if signed_definedness_query(goal).is_none() {
            // `defined(a + b)` over operands that carry definedness of their
            // own lowers to a conjunction; its outermost operation is the
            // overflow conjunct no other conjunct takes as an operand.
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_signed_definedness_with_operand_definedness(
                    search_input,
                    width,
                    operands,
                )?
            {
                return Ok(Some(closed));
            }
            return crate::surface::proof::ProofSearch::try_signed_definedness_after_operand_substitution(
                search_input,
                width,
                subtract,
                operands,
            );
        }
        let premises = crate::surface::proof::ProofSearch::signed_operand_bound_premises(
            search_input,
            width,
            operands,
        );
        if let Some(closed) = Self::try_signed_definedness_bounds(search_input, width, premises)? {
            return Ok(Some(closed));
        }
        crate::surface::proof::ProofSearch::try_signed_definedness_after_operand_substitution(
            search_input,
            width,
            subtract,
            operands,
        )
    }

    /// The constant bounds the context indexes under each operand, spelled
    /// through the operand's spelling in the goal.
    pub(in crate::surface::proof) fn signed_operand_bound_premises(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        operands: [(MachineOperandView<'_>, &SyntaxTerm); 2],
    ) -> Vec<CitedPremise> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("signed_operand_bound_premises");
        let assumptions = search_input.facts().assumptions();
        let mut premises = Vec::<CitedPremise>::new();
        for (term, surface) in operands {
            for fact in assumptions.signed_constant_bound_facts(width, term) {
                let Some(spelled) = spell_signed_bound(width, &fact, term, surface) else {
                    continue;
                };
                if !premises.iter().any(|p| p.kernel == fact) {
                    premises.push(CitedPremise {
                        kernel: fact,
                        spelling: spelled,
                    });
                }
            }
        }
        premises
    }

    /// A definedness goal that lowers to a conjunction with its operands'
    /// own definedness, such as `defined(pool->capacity - 1)` over a read
    /// through a resource view: each written operand's `defined(..)` is
    /// proved as a `have` by `close()` and cited beside the operands' bounds,
    /// which also discharge the read requirements beyond the exact-result
    /// range of the outer operation.
    pub(in crate::surface::proof) fn try_signed_definedness_with_operand_definedness(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        operands: [(MachineOperandView<'_>, &SyntaxTerm); 2],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_definedness_with_operand_definedness");
        let mut premises = crate::surface::proof::ProofSearch::signed_operand_bound_premises(
            search_input,
            width,
            operands,
        );
        if premises.is_empty() {
            return Ok(None);
        }
        let mut proof = search_input.clone();
        for (term, surface) in operands {
            if signed_width_constant_view(width, term).is_some() {
                continue;
            }
            let defined = SyntaxProposition::Defined {
                expression: surface.clone(),
            };
            if premises.iter().any(|p| p.spelling == defined) {
                continue;
            }
            let Ok(scope) = proof.driver().open_have(defined.clone()) else {
                return Ok(None);
            };
            let Some(kernel) = scope.goal().cloned() else {
                return Ok(None);
            };
            let Some(closed) = scope.driver().try_solve_closure()? else {
                return Ok(None);
            };
            proof = closed.join()?;
            premises.push(CitedPremise {
                kernel,
                spelling: defined,
            });
        }
        Self::try_signed_definedness_bounds(&proof, width, premises)
    }

    /// An operand whose summands are fixed by exact constant equalities,
    /// such as a count `A + n` with `A == 0`, is first restated without
    /// them: `count == n` is proved as a `have` by `close()`, `defined(n + 1)`
    /// as a `have` from the bounds of `n`, and the goal, rewritten by the
    /// first, closes from both. Each summand is a keyed lookup; nothing
    /// scans the context.
    pub(in crate::surface::proof) fn try_signed_definedness_after_operand_substitution(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        subtract: bool,
        operands: [(MachineOperandView<'_>, &SyntaxTerm); 2],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery(
            "try_signed_definedness_after_operand_substitution",
        );
        let assumptions = search_input.facts().assumptions();
        let mut proof = search_input.clone();
        let mut equalities = Vec::new();
        let mut restated = Vec::new();
        for (term, surface) in operands {
            let simpler = substitute_constant_summands(width, term, &|summand| {
                assumptions
                    .signed_constant_bound_facts(width, summand)
                    .iter()
                    .find_map(|fact| exact_signed_equality_constant(width, fact, summand))
            })
            .and_then(|substituted| {
                search_input.synthesize_machine_term_here(MachineOperandView::Shared(&substituted))
            });
            let Some(simpler) = simpler else {
                restated.push(surface.clone());
                continue;
            };
            let equality = SyntaxProposition::Comparison {
                left: surface.clone(),
                operator: ComparisonOperator::Equal,
                right: simpler.clone(),
            };
            if equalities.contains(&equality) {
                restated.push(simpler);
                continue;
            }
            let Ok(scope) = proof.driver().open_have(equality.clone()) else {
                return Ok(None);
            };
            let Some(scope) = (scope).driver().try_solve_closure()? else {
                return Ok(None);
            };
            proof = scope.join()?;
            equalities.push(equality);
            restated.push(simpler);
        }
        if equalities.is_empty() {
            return Ok(None);
        }
        let [left, right]: [SyntaxTerm; 2] = restated
            .try_into()
            .expect("one restated spelling per operand");
        let defined = SyntaxProposition::Defined {
            expression: if subtract {
                SyntaxTerm::Subtract(Box::new(left), Box::new(right))
            } else {
                SyntaxTerm::Add(Box::new(left), Box::new(right))
            },
        };
        let Ok(scope) = proof.driver().open_have(defined) else {
            return Ok(None);
        };
        let Some(scope) = (scope).driver().try_signed_definedness_closure()? else {
            return Ok(None);
        };
        let mut proof = scope.join()?;
        for equality in equalities {
            let Ok(rewritten) = proof.driver().apply_step(ProofStep::Rewrite(equality)) else {
                return Ok(None);
            };
            proof = rewritten;
        }
        if proof.is_complete() {
            return Ok(Some(proof));
        }
        crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))
    }

    /// `deduce(..)` on an `int32` or `int64` definedness goal: cite
    /// exactly the listed premises that bound an operand by a constant.
    pub(in crate::surface::proof) fn try_restricted_signed_definedness_closure(
        search_input: &Proof<'a>,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_restricted_signed_definedness_closure");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        if matches!(search_input.context.as_ref(), ProofContext::Pure(_))
            && let Some(tactics) = plan_int32_increment_definedness_theorem(goal, premise_pairs)
            && let Some(closed) = attempt::candidate_outcome(
                search_input.driver().try_generated_linear_script(&tactics),
            )?
            .flatten()
        {
            return Ok(Some(closed));
        }
        use crate::kernel::proof::arithmetic_special::{
            signed_constant_bound_on_view, signed_definedness_query,
        };
        let Some((width, operands, _)) = signed_definedness_query(goal) else {
            return Ok(None);
        };
        let premises = premise_pairs
            .iter()
            .filter(|(kernel, _)| {
                signed_constant_bound_on_view(width, kernel, operands[0].operand_view()).is_some()
                    || signed_constant_bound_on_view(width, kernel, operands[1].operand_view())
                        .is_some()
            })
            .map(|(kernel, spelling)| CitedPremise {
                kernel: kernel.clone(),
                spelling: spelling.clone(),
            })
            .collect::<Vec<_>>();
        Self::try_signed_definedness_bounds(search_input, width, premises)
    }
}
