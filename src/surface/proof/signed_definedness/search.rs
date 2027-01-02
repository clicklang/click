//! Discovery adapters over the existing persistent proof.
use super::*;
impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Prove the exact result bounds through ordinary Integer laws.
    pub(in crate::surface::proof) fn try_signed_definedness_bounds(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        premises: Vec<CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_definedness_bounds");
        let Some(sum) = search_input.signed_sum() else {
            return Ok(None);
        };
        if sum.format != signed_format(width) {
            return Ok(None);
        }
        let mut proof = search_input.clone();
        let mut listed = premises;
        for (operand, spelling) in sum.operands() {
            if let Some(domain) = CitedPremise::read_domain(operand, sum.format, spelling)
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
        for range in sum.operand_bounds() {
            let Some(next) = Self::ordinary_integer_fact(&proof, &range, &[])? else {
                return Ok(None);
            };
            proof = next;
            listed.push(range);
        }
        for bound in sum.result_bounds() {
            let Some(next) = Self::ordinary_integer_fact(&proof, &bound, &listed)? else {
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
        let Some(((width, operands, _), [surface_left, surface_right])) =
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
            let Some(domain) = CitedPremise::read_domain(term, signed_format(width), surface)
                .or_else(|| CitedPremise::signed_sum_domain(term, surface))
            else {
                continue;
            };
            if premises.iter().any(|p| p.kernel == domain.kernel) {
                continue;
            }
            let Ok(scope) = proof
                .driver()
                .open_have_kernel(domain.kernel, domain.spelling)
            else {
                return Ok(None);
            };
            let Some(closed) = scope.driver().try_solve_closure()? else {
                return Ok(None);
            };
            let (next, established) = closed.join_cited()?;
            proof = next;
            premises.push(established);
        }
        Self::try_signed_definedness_bounds(&proof, width, premises)
    }

    /// Remove summands proved zero by exact indexed equalities. Rewrite
    /// the open goal with each checked equation. This preserves the other
    /// conjuncts and the original memory reads when proving the smaller sum.
    pub(in crate::surface::proof) fn try_signed_definedness_after_operand_substitution(
        search_input: &Proof<'a>,
        width: SignedDefinedWidth,
        operands: [(MachineOperandView<'_>, &SyntaxTerm); 2],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery(
            "try_signed_definedness_after_operand_substitution",
        );
        let assumptions = search_input.facts().assumptions();
        let mut proof = search_input.clone();
        let mut equalities = Vec::<CitedPremise>::new();
        for (term, surface) in operands {
            let Some(simpler) = substitute_constant_summands(width, term, &|summand| {
                assumptions
                    .signed_constant_bound_facts(width, summand)
                    .iter()
                    .find_map(|fact| exact_signed_equality_constant(width, fact, summand))
            }) else {
                continue;
            };
            let reduced = MachineOperandView::Shared(&simpler);
            let kernel = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::written_machine_comparison(
                    CompareRelation::Equal.fact_format(signed_format(width)),
                    CompareRelation::Equal,
                    [term, reduced],
                ),
                true,
            );
            if equalities.iter().any(|p| p.kernel == kernel) {
                continue;
            }
            let Some(right) = search_input.synthesize_machine_term_here(reduced) else {
                continue;
            };
            let spelling = SyntaxProposition::Comparison {
                left: surface.clone(),
                operator: ComparisonOperator::Equal,
                right,
            };
            let Ok(scope) = proof.driver().open_have_kernel(kernel, spelling) else {
                return Ok(None);
            };
            let Some(scope) = scope.driver().try_solve_closure()? else {
                return Ok(None);
            };
            let (next, cited) = scope.join_cited()?;
            proof = next;
            equalities.push(cited);
        }
        if equalities.is_empty() {
            return Ok(None);
        }
        for equality in &equalities {
            let Ok(rewritten) = proof.driver().apply_cited_rewrite(equality) else {
                return Ok(None);
            };
            if rewritten.focused_discharged() {
                return Ok(Some(rewritten));
            }
            proof = rewritten;
        }
        if proof.goal() == search_input.goal() {
            return Ok(None);
        }
        if let Some(closed) = Self::try_direct_logical_closure(&proof)? {
            return Ok(Some(closed));
        }
        Self::try_signed_definedness_closure(&proof)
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
            && let Some((value, premise, one_first)) = [false, true].into_iter().find_map(|first| {
                int32_increment_bound(goal, premise_pairs, first)
                    .map(|(value, pair)| (value, CitedPremise::from_pair(pair), first))
            })
            && let Some(closed) = attempt::candidate_outcome(prove_increment(
                search_input,
                value,
                premise,
                one_first,
            ))?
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

/// The same bound justifies both orders. In the reversed case transport
/// the domain along equality of the two exact Integer sums.
fn prove_increment<'a>(
    input: &Proof<'a>,
    value: SyntaxTerm,
    bound: CitedPremise,
    one_first: bool,
) -> Result<Option<Proof<'a>>, ClickError> {
    let mut proof = input.driver().apply_cited_planned_theorem(
        TheoremApplication {
            name: "click::integer::int32_add_one_defined_of_lt_max".to_string(),
            arguments: vec![value].into(),
        },
        &[bound],
    )?;
    if one_first {
        let Some(sum) = input.signed_sum() else {
            return Ok(None);
        };
        let [one, value] = sum.values;
        let forward = value.clone().sum_or_difference(one.clone(), false);
        let reversed = one.clone().sum_or_difference(value.clone(), false);
        proof = proof.driver().apply_cited_planned_theorem(
            TheoremApplication {
                name: "click::integer::sum_commute".to_string(),
                arguments: vec![
                    forward.spelling().clone(),
                    value.spelling().clone(),
                    one.spelling().clone(),
                ]
                .into(),
            },
            &[forward.equal_to(&forward)],
        )?;
        proof = proof
            .driver()
            .apply_cited_rewrite(&reversed.equal_to(&forward))?;
    }
    proof.driver().apply_step(ProofStep::CloseByFact).map(Some)
}
