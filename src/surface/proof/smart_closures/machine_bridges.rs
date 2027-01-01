//! Ordinary observation and conditional bridges from explicitly selected facts.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::StoredConditionTerm;

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Decide only whether this local rule can consume the selected context.
    /// Discovery does not borrow omitted bounds or guards from ambient facts.
    pub(in crate::surface::proof) fn known_bridge_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<bool, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("known_bridge_using");
        let Some(goal) = input.goal() else {
            return Ok(false);
        };
        let readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(goal);
        let mut selected = Vec::with_capacity(premises.len());
        for premise in premises {
            let kernel = premise.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(false);
            }
            selected.push(kernel);
        }
        let facts = crate::kernel::proof::PureFactStore::from_selected_premises(&selected);
        // The mirrored spelling is already an exact indexed lookup in
        // `close()`. Keep restricted search tied to the selected facts.
        let mirrored =
            crate::kernel::mirrored_equality(goal).is_some_and(|premise| facts.contains(&premise));
        use crate::kernel::proof::fact_reasoning::{known_bridge_leaf, known_shifted_one};
        let check = |goal| {
            known_shifted_one(goal, &|bound| facts.contains(bound))
                || known_bridge_leaf(goal, &|p| facts.pure_known_available(p))
        };
        Ok(mirrored || check(goal) || readings.iter().any(check))
    }
}

fn integer_parts(proposition: &Proposition) -> Option<[crate::kernel::SharedIntegerTerm; 2]> {
    let (operator, [left, right], true) = proposition.written_integer_comparison()? else {
        return None;
    };
    match operator {
        Op::LessEqual | Op::LessThan | Op::Equal => Some([left, right]),
        Op::GreaterEqual | Op::GreaterThan => Some([right, left]),
        Op::NotEqual => None,
    }
}

/// `a == b` for a goal `(a as T) == (b as T)`, or for the `to_integer` of
/// both conversions, which it proves by congruence.
fn equality_before_common_conversion(goal: &SyntaxProposition) -> Option<SyntaxProposition> {
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = goal
    else {
        return None;
    };
    let observed = (
        integer_composition::observed_argument(left),
        integer_composition::observed_argument(right),
    );
    let (left, right) = match &observed {
        (Some(left), Some(right)) => (left, right),
        _ => (left, right),
    };
    let converted = |term: &SyntaxTerm| match term {
        SyntaxTerm::CUnary {
            op: CUnaryOp::Cast(CastShape { target_type, .. }),
            operand,
            ..
        } => Some((*target_type, operand.as_ref().clone())),
        _ => None,
    };
    let (left_type, left) = converted(left)?;
    let (right_type, right) = converted(right)?;
    (left_type == right_type).then(|| eq(left, right))
}

fn number(value: impl Into<BigInt>) -> SyntaxTerm {
    super::super::surface_synthesis::integer_typed_expression(surface_signed_integer_literal(
        &value.into(),
    ))
}
fn observe(value: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Call {
        name: "to_integer".into(),
        arguments: vec![value].into(),
    }
}
fn compare(left: SyntaxTerm, operator: ComparisonOperator, right: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left,
        operator,
        right,
    }
}
fn le(left: SyntaxTerm, right: SyntaxTerm) -> SyntaxProposition {
    compare(left, ComparisonOperator::LessEqual, right)
}
fn eq(left: SyntaxTerm, right: SyntaxTerm) -> SyntaxProposition {
    compare(left, ComparisonOperator::Equal, right)
}
fn mul(left: SyntaxTerm, right: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Multiply(Box::new(left), Box::new(right))
}
fn add(left: SyntaxTerm, right: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Add(Box::new(left), Box::new(right))
}
fn neg(value: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Negate(Box::new(value))
}
// Follow only the value explicitly named by this expression. Retained point
// wrappers are put on its operand, never replaced by a different point.
fn written_operands(
    input: &Proof<'_>,
    expression: &SyntaxTerm,
) -> Option<(SyntaxTerm, SyntaxTerm)> {
    written_operands_inner(input, expression, &mut std::collections::HashSet::new())
}
fn written_operands_inner(
    input: &Proof<'_>,
    expression: &SyntaxTerm,
    aliases: &mut std::collections::HashSet<String>,
) -> Option<(SyntaxTerm, SyntaxTerm)> {
    match expression {
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
            written_operands_inner(input, arguments.first()?, aliases)
        }
        SyntaxTerm::Binding(name) => {
            if !aliases.insert(name.clone()) {
                return None;
            }
            written_operands_inner(input, input.local_binding(name)?, aliases)
        }
        SyntaxTerm::CUnary { operand, .. }
        | SyntaxTerm::MemoryLoad {
            pointer: operand, ..
        } => written_operands_inner(input, operand, aliases),
        SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::BitwiseAnd(left, right) => {
            Some((left.as_ref().clone(), right.as_ref().clone()))
        }
        SyntaxTerm::At {
            selector,
            expression,
        } => {
            let (left, right) = written_operands_inner(input, expression, aliases)?;
            Some((
                SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(left),
                },
                SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(right),
                },
            ))
        }
        SyntaxTerm::Old(expression) => {
            let (left, right) = written_operands_inner(input, expression, aliases)?;
            Some((
                SyntaxTerm::Old(Box::new(left)),
                SyntaxTerm::Old(Box::new(right)),
            ))
        }
        _ => None,
    }
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Compose two intrinsic operand bounds without selecting ambient facts.
    /// The generated proof checks each operand at the observation in the goal.
    pub(in crate::surface::proof) fn try_intrinsic_sum_bound(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_intrinsic_sum_bound");
        use crate::kernel::machine_integer::range::observation_range;
        use crate::kernel::{IntegerNode, KernelIntegerOperator, SharedIntegerTerm};

        let Some((operator, [left, right], true)) = input
            .goal()
            .and_then(Proposition::written_integer_comparison)
        else {
            return Ok(None);
        };
        let (left, right) = match operator {
            crate::kernel::IntegerComparisonOperator::LessEqual => (left, right),
            crate::kernel::IntegerComparisonOperator::GreaterEqual => (right, left),
            _ => return Ok(None),
        };
        let (upper, a, b, target) = match (left.node(), right.node()) {
            (
                IntegerNode::Binary(KernelIntegerOperator::Add, a, b),
                IntegerNode::Constant(target),
            ) => (true, a, b, target),
            (
                IntegerNode::Constant(target),
                IntegerNode::Binary(KernelIntegerOperator::Add, a, b),
            ) => (false, a, b, target),
            _ => return Ok(None),
        };
        let endpoint = |term: &SharedIntegerTerm| match term.node() {
            IntegerNode::Machine(value) => {
                let (min, max) = observation_range(&value);
                Some(if upper { max } else { min })
            }
            IntegerNode::Constant(value) => Some(value.clone()),
            _ => None,
        };
        let (Some(a_bound), Some(b_bound)) = (endpoint(&a), endpoint(&b)) else {
            return Ok(None);
        };
        let sum = &a_bound + &b_bound;
        if (upper && &sum > target) || (!upper && &sum < target) {
            return Ok(None);
        }

        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison { left, right, .. }) = goal_spelling
            .as_ref()
            .and_then(integer_composition::canonical_surface)
        else {
            return Ok(None);
        };
        let mut source = if upper { left } else { right };
        while let SyntaxTerm::IntegerContext(inner) = source {
            source = *inner;
        }
        let SyntaxTerm::Add(a_source, b_source) = source else {
            return Ok(None);
        };
        let spelling = |term: &SharedIntegerTerm, source: SyntaxTerm| {
            term.as_constant()
                .map_or(source, |value| number(value.clone()))
        };
        let a_source = spelling(&a, *a_source);
        let b_source = spelling(&b, *b_source);
        let orient = |value, bound| {
            if upper {
                (value, bound)
            } else {
                (bound, value)
            }
        };
        let (a_left, a_right) = orient(a_source, number(a_bound));
        let (b_left, b_right) = orient(b_source, number(b_bound));
        let operands = [
            le(a_left.clone(), a_right.clone()),
            le(b_left.clone(), b_right.clone()),
        ];
        let mut proof = input.clone();
        for operand in &operands {
            proof = proof
                .driver()
                .apply_step(have(operand.clone(), vec![ProofStep::CloseByFact]))?;
        }

        let left = add(a_left.clone(), b_left.clone());
        let right = add(a_right.clone(), b_right.clone());
        let composition = integer_application(
            "add_le",
            vec![a_left, a_right, b_left, b_right],
            operands.to_vec(),
        );
        if &sum == target {
            let closed = proof.driver().apply_step_then_close(composition)?;
            return Ok(closed.focused_discharged().then_some(closed));
        }
        let combined = le(left.clone(), right.clone());
        proof = proof.driver().apply_step(have(
            combined.clone(),
            vec![composition, ProofStep::CloseByFact],
        ))?;

        let target = number(target.clone());
        let (a, b, c, premises) = if upper {
            let weakening = le(right.clone(), target.clone());
            (left, right, target, [combined, weakening])
        } else {
            let weakening = le(target.clone(), left.clone());
            (target, left, right, [weakening, combined])
        };
        let weakening = &premises[usize::from(upper)];
        proof = proof
            .driver()
            .apply_step(have(weakening.clone(), vec![ProofStep::CloseByFact]))?;
        let proof = proof.driver().apply_step_then_close(integer_application(
            "le_trans",
            vec![a, b, c],
            premises.to_vec(),
        ))?;
        Ok(proof.focused_discharged().then_some(proof))
    }

    /// Replace the widened uint32-sum shortcut with its ordinary observation
    /// identity and selected Integer proof. Native widening is value preserving;
    /// the sum's int64 range follows from its operands' uint32 type ranges.
    pub(in crate::surface::proof) fn try_widened_unsigned_sum_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_widened_unsigned_sum_using");
        let goal_spelling = input.goal_spelling();
        let (Some(goal), Some(surface)) = (input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let Proposition::ConditionIs(condition, _) = goal else {
            return Ok(None);
        };
        if crate::kernel::PureFactContext::new()
            .widened_unsigned_sum_bound_premises(condition.producer_view())
            .is_none()
            || signed_intervals::has_retained_read_source(surface)
            || premises
                .iter()
                .any(|premise| signed_intervals::has_retained_read_source(&premise.spelling))
        {
            return Ok(None);
        }
        for source in premises {
            let kernel = source.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
        }
        // Only the goal's operations need identities; unrelated cited
        // expressions must not introduce extra overflow obligations.
        let identities = operation_identities(machine_observations(goal, &[]));
        let identities = identities.iter().collect::<Vec<_>>();
        let Ok(ProvedIdentities {
            proof, established, ..
        }) = Self::prove_operation_identities(input, &identities, Some(premises))?
        else {
            return Ok(None);
        };
        let mut sources = premises.to_vec();
        sources.extend(
            established
                .into_iter()
                .map(|(kernel, spelling)| CitedPremise { kernel, spelling }),
        );
        Self::try_integer_composition_using(&proof, &sources)
    }

    /// A selected upper bound of zero pins an unsigned 64-bit word to zero.
    /// Carry the bound to Integer and use antisymmetry with the type minimum.
    fn try_uint64_zero_equality_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_uint64_zero_equality_using");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let Some((MachineIntegerType::Int64, CompareRelation::Equal, [left, right], true)) =
            goal.machine_comparison_operands()
        else {
            return Ok(None);
        };
        let value = if is_zero_word64(right) {
            left
        } else if is_zero_word64(left) {
            right
        } else {
            return Ok(None);
        };
        let zero =
            crate::kernel::KernelTerm::written_machine_literal(MachineIntegerType::UInt64, 0);
        let upper = Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt64,
                CompareRelation::LessEqual,
                [value, MachineOperandView::Shared(&zero)],
            ),
            true,
        );
        let forms = crate::surface::proof::order_claim_forms(&upper);
        let mut selected = None;
        for premise in premises {
            check_verification_deadline()?;
            let kernel = premise.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
            if selected.is_none() && (kernel == upper || forms.contains(&kernel)) {
                selected = Some((kernel, premise));
            }
        }
        let Some((kernel, surface)) = selected else {
            return Ok(None);
        };
        let observed = observed_native_surface_comparison(&kernel, &surface.spelling);
        let Some(SyntaxProposition::Comparison {
            left: value,
            operator: ComparisonOperator::LessEqual,
            ..
        }) = integer_composition::canonical_surface(&observed)
        else {
            return Ok(None);
        };
        let zero = number(0);
        let upper = le(value.clone(), zero.clone());
        let lower = le(zero.clone(), value.clone());
        let equation = eq(value.clone(), zero.clone());
        attempt::candidate_outcome(
            input
                .driver()
                .apply_step(have(upper.clone(), vec![ProofStep::CloseByFact]))
                .and_then(|proof| {
                    proof
                        .driver()
                        .apply_step(have(lower.clone(), vec![ProofStep::CloseByFact]))
                })
                .and_then(|proof| {
                    proof.driver().apply_step(have(
                        equation,
                        vec![
                            integer_application(
                                "le_antisymmetric",
                                vec![value, zero],
                                vec![upper, lower],
                            ),
                            ProofStep::CloseByFact,
                        ],
                    ))
                })
                .and_then(|proof| proof.driver().apply_step(ProofStep::CloseByFact)),
        )
    }

    /// Prove one explicitly bounded shift or mask through local observation
    /// facts. The arithmetic in this route uses only the ordinary emitter.
    pub(in crate::surface::proof) fn try_machine_bridge_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_machine_bridge_using");
        if let Some(closed) = Self::try_uint64_zero_equality_using(input, premises)? {
            return Ok(Some(closed));
        }
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let has_root = |value: &crate::kernel::SharedIntegerTerm| {
            value.machine().is_some_and(|machine| {
                machine.operand_view().binary().is_some_and(|(_, op, _)| {
                    matches!(
                        op,
                        MachineBinaryOp::ShiftLeft
                            | MachineBinaryOp::ShiftRight
                            | MachineBinaryOp::BitwiseAnd
                    )
                })
            })
        };
        let mut roots =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(goal);
        if roots.is_empty() {
            roots.push(goal.clone());
        }
        if !roots
            .iter()
            .filter_map(integer_parts)
            .any(|operands| operands.iter().any(has_root))
        {
            return Ok(None);
        }
        let goal_spelling = input.goal_spelling();
        let Some(written_goal) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let observed_goal = observed_native_surface_comparison(goal, written_goal);
        let Some(canonical) = integer_composition::canonical_surface(&observed_goal) else {
            return Ok(None);
        };
        let SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } = canonical
        else {
            return Ok(None);
        };
        let lowered = input.lower_integer_surface_proposition(
            &compare(left.clone(), operator, right.clone()),
            "machine bridge goal",
        )?;
        let mut readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(&lowered);
        if readings.is_empty() {
            readings.push(lowered);
        }
        let Some([ka, kb]) = readings
            .iter()
            .filter_map(integer_parts)
            .find(|operands| operands.iter().any(has_root))
        else {
            return Ok(None);
        };
        for source in premises {
            let kernel = source.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
        }
        for (term, surface) in [(&ka, &left), (&kb, &right)] {
            let Some(machine) = term.machine() else {
                continue;
            };
            let Some((format, op, [lhs, rhs])) = machine.operand_view().binary() else {
                continue;
            };
            if format.bits() != machine.ty().bits() {
                continue;
            }
            let format = machine.ty();
            let mut commuted = false;
            let mut amount =
                if matches!(op, MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight) {
                    crate::kernel::machine_integer::bounds::constant_shift_count(rhs)
                        .map(BigInt::from)
                } else {
                    rhs.direct_literal()
                        .and_then(|n| n.constant_at(format))
                        .map(|n| n.to_integer())
                };
            if amount.is_none() && op == MachineBinaryOp::BitwiseAnd {
                commuted = true;
                amount = lhs
                    .direct_literal()
                    .and_then(|n| n.constant_at(format))
                    .map(|n| n.to_integer());
            }
            let Some(amount) = amount else {
                continue;
            };
            let Some((left, right)) = written_operands(input, surface) else {
                continue;
            };
            let source = if commuted { right } else { left };
            let source = observe(SyntaxTerm::CUnary {
                operand: Box::new(source),
                op: CUnaryOp::Cast(CastShape::new(
                    format.program_type(),
                    crate::kernel::IntegerCastMode::CConversion,
                )),
            });
            let observed = surface.clone();
            let mut proof = input.clone();
            let mut cited = premises.to_vec();
            // Every new fact is retained by the ordinary have driver.
            let known = |proof: &mut Proof<'a>,
                         cited: &mut Vec<CitedPremise>,
                         claim: SyntaxProposition|
             -> Result<(), ClickError> {
                *proof = proof
                    .driver()
                    .apply_step(have(claim.clone(), vec![ProofStep::CloseByFact]))?;
                cited.push(proof.cite_premise(claim, "selected premise")?);
                Ok(())
            };
            match op {
                MachineBinaryOp::BitwiseAnd if amount >= BigInt::zero() => {
                    known(&mut proof, &mut cited, le(number(0), observed.clone()))?;
                    known(&mut proof, &mut cited, le(observed.clone(), number(amount)))?;
                    let nonnegative = le(number(0), source.clone());
                    let scope = proof.driver().open_have(nonnegative.clone())?;
                    if let Some(closed) = scope.driver().try_integer_composition_using(&cited)? {
                        proof = closed.join()?;
                        cited.push(proof.cite_premise(nonnegative, "selected premise")?);
                        known(&mut proof, &mut cited, le(observed.clone(), source))?;
                    }
                }
                MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight => {
                    let Some(count) = amount.to_u32().filter(|n| *n < format.bits()) else {
                        continue;
                    };
                    let scale = BigInt::one() << count;
                    if op == MachineBinaryOp::ShiftLeft {
                        let (source_min, source_max) = format.bounds();
                        known(
                            &mut proof,
                            &mut cited,
                            le(number(source_min), source.clone()),
                        )?;
                        known(
                            &mut proof,
                            &mut cited,
                            le(source.clone(), number(source_max)),
                        )?;
                        let factor_bound = le(number(scale.clone()), number(scale.clone()));
                        known(&mut proof, &mut cited, factor_bound)?;
                        let exact = mul(number(scale.clone()), source.clone());
                        let (min, max) = format.bounds();
                        let mut bounds = Vec::new();
                        if format.is_signed() {
                            bounds.push(le(number(0), source.clone()));
                            bounds.push(le(source.clone(), number(format.bounds().1 >> count)));
                        }
                        bounds.extend([
                            le(number(min), exact.clone()),
                            le(exact.clone(), number(max)),
                        ]);
                        for bound in bounds {
                            let scope = proof.driver().open_have(bound.clone())?;
                            let closed = if matches!(bound, SyntaxProposition::Comparison { ref left, ref right, .. } if matches!(left,SyntaxTerm::Multiply(..)) || matches!(right, SyntaxTerm::Multiply(..)))
                            {
                                scope.driver().try_product_bound_using(&cited)?
                            } else {
                                scope.driver().try_integer_composition_using(&cited)?
                            };
                            let Some(closed) = closed else {
                                return Ok(None);
                            };
                            proof = closed.join()?;
                            cited.push(proof.cite_premise(bound, "selected premise")?);
                        }
                        let identity = eq(observed.clone(), exact.clone());
                        proof = proof
                            .driver()
                            .apply_step(have(identity.clone(), vec![ProofStep::CloseByFact]))?;
                        let lower = term == &kb;
                        let endpoint = if lower {
                            ka.as_constant()
                        } else {
                            kb.as_constant()
                        };
                        if let Some(endpoint) = endpoint {
                            let endpoint = if operator == ComparisonOperator::LessThan {
                                if lower {
                                    endpoint + BigInt::one()
                                } else {
                                    endpoint - BigInt::one()
                                }
                            } else {
                                endpoint.clone()
                            };
                            let product_bound = if lower {
                                le(number(endpoint), exact.clone())
                            } else {
                                le(exact.clone(), number(endpoint))
                            };
                            let scope = proof.driver().open_have(product_bound.clone())?;
                            let Some(closed) = scope.driver().try_product_bound_using(&cited)?
                            else {
                                return Ok(None);
                            };
                            proof = closed.join()?;
                            proof = proof.driver().apply_step(ProofStep::Rewrite(identity))?;
                            if proof.focused_discharged() {
                                return Ok(Some(proof));
                            }
                            if let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact) {
                                return Ok(Some(closed));
                            }
                            cited = vec![proof.cite_premise(product_bound, "selected premise")?];
                        } else {
                            cited.push(proof.cite_premise(identity, "selected premise")?);
                        }
                    } else {
                        let slack: BigInt = &scale - 1;
                        let scaled = mul(number(scale.clone()), observed.clone());
                        known(&mut proof, &mut cited, le(scaled.clone(), source.clone()))?;
                        known(
                            &mut proof,
                            &mut cited,
                            le(source, add(scaled, number(slack.clone()))),
                        )?;
                        // Integer rounding is explicit. For a lower bound,
                        // negate the quotient and the requested endpoint.
                        let lower = term == &kb;
                        let endpoint = if lower {
                            ka.as_constant()
                        } else {
                            kb.as_constant()
                        };
                        let Some(endpoint) = endpoint else {
                            return Ok(None);
                        };
                        let endpoint = if operator == ComparisonOperator::LessThan {
                            if lower {
                                endpoint + BigInt::one()
                            } else {
                                endpoint - BigInt::one()
                            }
                        } else {
                            endpoint.clone()
                        };
                        let q = if lower {
                            neg(observed.clone())
                        } else {
                            observed.clone()
                        };
                        let bound = if lower { -&endpoint } else { endpoint.clone() };
                        let threshold = add(
                            mul(number(bound.clone()), number(scale.clone())),
                            number(slack.clone()),
                        );
                        let raw_scaled = if lower {
                            neg(mul(number(scale.clone()), observed.clone()))
                        } else {
                            mul(number(scale.clone()), observed.clone())
                        };
                        if crate::instrumentation::deadline_exceeded_with_work(
                            (bound.bits() as usize + 1).saturating_mul(scale.bits() as usize + 1),
                        ) {
                            return Ok(None);
                        }
                        let threshold_value = number(&bound * &scale + &slack);
                        let threshold_equality = eq(threshold.clone(), threshold_value.clone());
                        proof = proof.driver().apply_step(have(
                            threshold_equality.clone(),
                            vec![ProofStep::CloseByFact],
                        ))?;
                        let raw_bound = le(raw_scaled.clone(), threshold_value);
                        let scope = proof.driver().open_have(raw_bound.clone())?;
                        let Some(closed) = scope.driver().try_integer_composition_using(&cited)?
                        else {
                            return Ok(None);
                        };
                        proof = closed.join()?;
                        let commuted = eq(
                            mul(q.clone(), number(scale.clone())),
                            mul(number(scale.clone()), q.clone()),
                        );
                        proof = proof.driver().apply_step(have(
                            commuted.clone(),
                            vec![
                                integer_application(
                                    "multiply_commutative",
                                    vec![q.clone(), number(scale.clone())],
                                    vec![],
                                ),
                                ProofStep::CloseByFact,
                            ],
                        ))?;
                        if lower {
                            let negated =
                                eq(mul(number(scale.clone()), q.clone()), raw_scaled.clone());
                            proof = proof.driver().apply_step(have(
                                negated,
                                vec![
                                    integer_application(
                                        "multiply_negate",
                                        vec![number(scale.clone()), observed],
                                        vec![],
                                    ),
                                    ProofStep::CloseByFact,
                                ],
                            ))?;
                        }
                        let scaled_bound = le(mul(q.clone(), number(scale.clone())), threshold);
                        // Congruence combines the two named equations when the
                        // quotient was negated; then one rewrite exposes raw_bound.
                        let equality = eq(mul(q.clone(), number(scale.clone())), raw_scaled);
                        proof = proof
                            .driver()
                            .apply_step(have(equality.clone(), vec![ProofStep::CloseByFact]))?;
                        proof = proof.driver().apply_step(have(
                            scaled_bound.clone(),
                            vec![
                                ProofStep::Rewrite(equality),
                                ProofStep::Rewrite(threshold_equality),
                                ProofStep::CloseByFact,
                            ],
                        ))?;
                        let rounded = le(q.clone(), number(bound.clone()));
                        proof = proof.driver().apply_step(have(
                            rounded.clone(),
                            vec![
                                integer_application(
                                    "round_down_le",
                                    vec![
                                        q,
                                        number(bound),
                                        number(scale.clone()),
                                        number(slack.clone()),
                                    ],
                                    vec![
                                        compare(
                                            number(0),
                                            ComparisonOperator::LessThan,
                                            number(scale.clone()),
                                        ),
                                        compare(
                                            number(slack),
                                            ComparisonOperator::LessThan,
                                            number(scale),
                                        ),
                                        scaled_bound,
                                    ],
                                ),
                                ProofStep::CloseByFact,
                            ],
                        ))?;
                        cited.push(proof.cite_premise(rounded, "selected premise")?);
                    }
                }
                _ => continue,
            }
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
            if let Some(closed) = Self::try_integer_composition_using(&proof, &cited)? {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }
}

// Do not detach a conditional from a binder or a program point. The
// mathematical/native context is retained so a native arm equation does not
// accidentally become an Integer conditional with different branch types.
pub(super) fn conditional_candidates<'s>(
    left: &'s SyntaxTerm,
    right: &'s SyntaxTerm,
    mathematical: bool,
    remaining: &mut usize,
) -> Result<Vec<(&'s SyntaxTerm, bool)>, &'static str> {
    use SyntaxTerm as E;
    let mut pending = vec![(right, mathematical, 0), (left, mathematical, 0)];
    let mut result = Vec::new();
    while let Some((expression, mathematical, depth)) = pending.pop() {
        if *remaining == 0 || crate::instrumentation::deadline_exceeded_with_work(1) {
            return Err("conditional expansion reached its work or 4096-node bound");
        }
        *remaining -= 1;
        if depth >= 256 {
            return Err("conditional expansion reached its source depth bound");
        }
        match expression {
            // Visit only the selected arm, after the outer equation has been
            // rewritten. An inactive arm may not have an evaluable domain.
            E::If { .. } => result.push((expression, mathematical)),
            E::IntegerContext(inner) => pending.push((inner, true, depth + 1)),
            E::CUnary { operand, .. } => pending.push((operand, false, depth + 1)),
            E::Negate(inner) | E::BitwiseNot(inner) => {
                pending.push((inner, mathematical, depth + 1));
            }
            E::Add(a, b)
            | E::Subtract(a, b)
            | E::Multiply(a, b)
            | E::Divide(a, b)
            | E::Remainder(a, b)
            | E::ShiftLeft(a, b)
            | E::ShiftRight(a, b)
            | E::RustShiftLeft(a, b)
            | E::RustShiftRight(a, b)
            | E::BitwiseAnd(a, b)
            | E::BitwiseOr(a, b)
            | E::BitwiseXor(a, b) => {
                pending.push((b, mathematical, depth + 1));
                pending.push((a, mathematical, depth + 1));
            }
            E::AlgebraicConstructor { arguments, .. } => {
                pending.extend(arguments.iter().rev().map(|arg| (arg, false, depth + 1)));
            }
            E::Call { name, arguments } => {
                let mathematical = matches!(
                    name.rsplit("::").next(),
                    Some("truncating_quotient" | "truncating_remainder")
                );
                pending.extend(
                    arguments
                        .iter()
                        .rev()
                        .map(|argument| (argument, mathematical, depth + 1)),
                );
            }
            _ => {}
        }
    }
    Ok(result)
}

/// Select the first conditional in an order's operands, left first. Never
/// enter a binder or an inactive arm. The stack holds one slice per level
/// even for a call with many arguments.
fn conditional_in_order(
    mut goal: &Proposition,
) -> Result<Option<(Proposition, [Proposition; 2])>, &'static str> {
    use crate::kernel::KernelTermNode as Node;
    while let Proposition::Not(inner) = goal {
        goal = inner;
    }
    let Proposition::ConditionIs(condition, _) = goal else {
        return Ok(None);
    };
    let root = condition.producer_view().root();
    let operands = match root.node() {
        Node::BoolCompare {
            relation,
            arguments,
            ..
        } if *relation != CompareRelation::Equal => arguments,
        Node::IntegerCompare {
            operator,
            arguments,
        } if !matches!(operator, Op::Equal | Op::NotEqual) => arguments,
        _ => return Ok(None),
    };
    let mut first = None;
    visit_conditionals(operands, |choice| {
        first = conditional_equations(choice);
        false
    })?;
    Ok(first)
}

/// Walk the visible choices once, left to right. Stop on a false return.
/// Nested arms become visible only after rewriting their enclosing choice.
fn visit_conditionals(
    operands: &[crate::kernel::KernelTerm],
    mut visit: impl FnMut(&crate::kernel::KernelTerm) -> bool,
) -> Result<(), &'static str> {
    use crate::kernel::KernelTermNode as Node;
    let mut stack = vec![operands];
    let mut remaining = 4096;
    while let Some(level) = stack.last_mut() {
        let Some((term, rest)) = level.split_first() else {
            stack.pop();
            continue;
        };
        *level = rest;
        if remaining == 0 || crate::instrumentation::deadline_exceeded_with_work(1) {
            return Err("conditional expansion reached its work or 4096-node bound");
        }
        remaining -= 1;
        if stack.len() > 256 {
            return Err("conditional expansion reached its term depth bound");
        }
        match term.node() {
            Node::If { .. } if !visit(term) => break,
            Node::IntegerOperation { .. }
            | Node::MachineObservation { .. }
            | Node::MachineBinary { .. }
            | Node::MachineUnary { .. }
            | Node::MachineWordCall { .. }
            | Node::Call { .. }
            | Node::CallArgument(_)
            | Node::Constructor(_)
            | Node::AlgebraicCall(_) => stack.push(term.children()),
            _ => {}
        }
    }
    Ok(())
}

/// Both the split and the selected equations use the conditional's own
/// type. In particular, an observed machine word keeps its native width.
pub(super) fn conditional_equations(
    choice: &crate::kernel::KernelTerm,
) -> Option<(Proposition, [Proposition; 2])> {
    use crate::kernel::{KernelTerm, KernelTermNode, KernelType};
    let KernelTermNode::If {
        arguments: [guard, yes, no],
    } = choice.node()
    else {
        return None;
    };
    let equation = |arm: &KernelTerm| {
        let sides = [choice.clone(), arm.clone()];
        let equality = match choice.ty() {
            KernelType::Program(ty) => KernelTerm::boolean_comparison_raw(
                MachineIntegerType::from_program_type(*ty)?,
                CompareRelation::Equal,
                sides,
            ),
            KernelType::Integer => KernelTerm::integer_comparison(Op::Equal, sides).ok()?,
            KernelType::Bool => KernelTerm::boolean_equal_raw(sides),
            _ => return None,
        };
        Some(Proposition::condition_is(
            StoredConditionTerm::from_root(equality)?,
            true,
        ))
    };
    Some((
        Proposition::condition_is(StoredConditionTerm::from_root(guard.clone())?, true),
        [equation(yes)?, equation(no)?],
    ))
}

pub(super) fn non_numeric_conditional_goal(goal: &Proposition) -> bool {
    let goal = match goal {
        Proposition::Not(body) => body.as_ref(),
        _ => goal,
    };
    matches!(goal, Proposition::ConditionIs(condition, _) if {
        let view = condition.producer_view();
        view.equality().is_some() || view.conditional().is_some() || view.algebraic_equality().is_some()
    }) || matches!(
        goal,
        Proposition::Equal(Term::Algebraic(_), Term::Algebraic(_))
    )
}

/// Guard readings live for exactly one goal. A rewritten goal or an
/// outcome proof with new bindings starts a fresh set of readings.
#[derive(Default)]
pub(in crate::surface::proof) struct ConditionalGuards {
    readings: Option<std::collections::HashMap<SyntaxProposition, Option<Proposition>>>,
}

impl ConditionalGuards {
    fn collect(
        input: &Proof<'_>,
    ) -> Result<std::collections::HashMap<SyntaxProposition, Option<Proposition>>, ClickError> {
        let mut readings = std::collections::HashMap::new();
        let mut goal = input.goal();
        while let Some(Proposition::Not(inner)) = goal {
            goal = Some(inner);
        }
        if let Some(Proposition::ConditionIs(condition, _)) = goal {
            visit_conditionals(condition.producer_view().root().children(), |choice| {
                let crate::kernel::KernelTermNode::If {
                    arguments: [guard, _, _],
                } = choice.node()
                else {
                    unreachable!()
                };
                if let Some(stored) = StoredConditionTerm::from_root(guard.clone()) {
                    let fact = Proposition::condition_is(stored, true);
                    if let Some(surface) = input.structural_proposition_candidate(&fact) {
                        // A spelling shared by different reads is ambiguous.
                        let slot = readings
                            .entry(surface)
                            .or_insert_with(|| Some(fact.clone()));
                        if slot.as_ref() != Some(&fact) {
                            *slot = None;
                        }
                    }
                }
                true
            })
            .map_err(|message| input.step_error(message))?;
        }
        Ok(readings)
    }

    pub(super) fn read(
        &mut self,
        input: &Proof<'_>,
        positive: &SyntaxProposition,
        label: &'static str,
    ) -> Result<Proposition, ClickError> {
        if self.readings.is_none() {
            self.readings = Some(Self::collect(input)?);
        }
        let readings = self.readings.as_mut().expect("collected guards");
        if let Some(Some(fact)) = readings.get(positive) {
            return Ok(fact.clone());
        }
        // An alternate written guard still needs one reading in this scope.
        let fact = input.lower_cited_surface_proposition(positive, label)?;
        readings.insert(positive.clone(), Some(fact.clone()));
        Ok(fact)
    }
}

// Branch selection emits local equations and rewrites. Arithmetic after
// those rewrites remains in the existing ordinary proof emitters.
impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn rewrite_conditional_arms_using(
        input: &Proof<'a>,
        premises: &[CitedPremise],
        mut guards: ConditionalGuards,
    ) -> Result<Option<(Proof<'a>, Vec<CitedPremise>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("rewrite_conditional_arms_using");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        // The arithmetic planner can observe a native comparison as Integer.
        // Arm equations must keep the native type of the conditional itself.
        let native = matches!(goal, Proposition::ConditionIs(condition, _)
            if condition.operand_view().comparison().is_some());
        let mathematical = !native && integer_affine_claim(goal).is_some();
        if !mathematical
            && !native
            && !non_numeric_conditional_goal(goal)
            && !crate::kernel::machine_integer::comparison::integer_readings_with_promotions(goal)
                .iter()
                .any(|reading| integer_affine_claim(reading).is_some())
        {
            return Ok(None);
        }
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison { left, right, .. }) = goal_spelling
            .as_ref()
            .and_then(integer_composition::canonical_surface)
        else {
            return Ok(None);
        };
        let mut remaining = 4096;
        // Ordinary arithmetic goals should not construct a selected fact
        // context when their written expression contains no conditional.
        if conditional_candidates(&left, &right, mathematical, &mut remaining)
            .map_err(|message| input.step_error(message))?
            .is_empty()
        {
            return Ok(None);
        }
        let mut selected = Vec::new();
        for source in premises {
            if !input
                .facts()
                .listed_premise_available(&source.kernel, &[], false)
            {
                return Ok(None);
            }
            selected.push(source.kernel.clone());
        }
        let facts = crate::kernel::proof::PureFactStore::from_ordered(&selected);
        let mut proof = input.clone();
        let mut sources = premises.to_vec();
        let mut changed = false;
        for _ in 0..64 {
            let goal_spelling = proof.goal_spelling();
            let Some(SyntaxProposition::Comparison { left, right, .. }) = goal_spelling
                .as_ref()
                .and_then(integer_composition::canonical_surface)
            else {
                break;
            };
            let candidates = conditional_candidates(&left, &right, mathematical, &mut remaining)
                .map_err(|message| proof.step_error(message))?;
            let mut next = None;
            'candidate: for (expression, mathematical) in candidates {
                let SyntaxTerm::If {
                    condition,
                    then_branch,
                    else_branch,
                } = expression
                else {
                    unreachable!("conditional candidate");
                };
                let positive = guards.read(&proof, condition, "conditional bridge guard")?;
                let negative =
                    crate::surface::proof::surface_lowering::lowered_negation(positive.clone());
                for (guard, arm, lowered) in [
                    (condition.as_ref().clone(), then_branch, positive),
                    (
                        SyntaxProposition::Not(condition.clone()),
                        else_branch,
                        negative,
                    ),
                ] {
                    if !facts.pure_known_available(&lowered)
                        && !crate::surface::planning::solve::computes_with_known(&lowered)
                    {
                        // Arm equality checks use the guard as written. If a
                        // cited Integer order spells it differently, publish
                        // the exact guard before checking the selected arm.
                        use crate::kernel::machine_integer::comparison::integer_readings_with_promotions;
                        use crate::kernel::proof::fact_reasoning::{
                            known_bridge_leaf, order_claim_forms,
                        };
                        if matches!(
                            lowered.written_integer_comparison(),
                            Some((
                                Op::LessThan | Op::LessEqual | Op::GreaterThan | Op::GreaterEqual,
                                _,
                                _
                            ))
                        ) && order_claim_forms(&lowered)
                            .iter()
                            .any(|form| facts.contains(form))
                            && proof.goal().is_some_and(|goal| {
                                let known = |premise: &Proposition| {
                                    premise == &lowered || facts.pure_known_available(premise)
                                };
                                // A native goal is read through its Integer
                                // reading, as checking reads it.
                                known_bridge_leaf(goal, &known)
                                    || (native
                                        && integer_readings_with_promotions(goal)
                                            .iter()
                                            .any(|reading| known_bridge_leaf(reading, &known)))
                            })
                        {
                            let guarded = proof
                                .driver()
                                .apply_step(have(guard, vec![ProofStep::CloseByFact]))?;
                            let closed = if guarded.focused_discharged() {
                                guarded
                            } else {
                                guarded.driver().apply_step(ProofStep::CloseByFact)?
                            };
                            return Ok(Some((closed, sources)));
                        }
                        continue;
                    }
                    let left = if mathematical {
                        super::super::surface_synthesis::integer_typed_expression(
                            expression.clone(),
                        )
                    } else {
                        expression.clone()
                    };
                    let equality = compare(left, ComparisonOperator::Equal, arm.as_ref().clone());
                    let Ok(equation) = proof
                        .driver()
                        .apply_step(have(equality.clone(), vec![ProofStep::CloseByFact]))
                    else {
                        continue;
                    };
                    let equality = CitedPremise::from_have(&equation, equality);
                    if equation.focused_discharged() {
                        sources.push(equality);
                        return Ok(Some((equation, sources)));
                    }
                    // A Boolean conditional equated with a literal arm lowers to
                    // its bare guard, which may be no equation to rewrite by.
                    let Some(rewritten) = attempt::candidate_outcome(
                        equation.driver().apply_cited_rewrite(&equality),
                    )?
                    else {
                        continue;
                    };
                    if rewritten.goal() == proof.goal() {
                        continue;
                    }
                    next = Some((rewritten, equality));
                    break 'candidate;
                }
            }
            let Some((rewritten, equality)) = next else {
                break;
            };
            proof = rewritten;
            guards = ConditionalGuards::default();
            sources.push(equality);
            changed = true;
            if proof.focused_discharged() {
                return Ok(Some((proof, sources)));
            }
        }
        if !changed {
            return Ok(None);
        }
        Ok(Some((proof, sources)))
    }

    pub(in crate::surface::proof) fn try_conditional_bridge_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_conditional_bridge_using");
        let (proof, sources) = match Self::rewrite_conditional_arms_using(
            input,
            premises,
            ConditionalGuards::default(),
        )? {
            Some(rewritten) => rewritten,
            None => {
                if let Some(closed) =
                    attempt::candidate_outcome(Self::try_conditional_bound_using(input, premises))?
                        .flatten()
                {
                    return Ok(Some(closed));
                }
                let selected = premises
                    .iter()
                    .map(|premise| premise.kernel.clone())
                    .collect::<Vec<_>>();
                let facts = crate::kernel::proof::PureFactStore::from_ordered(&selected);
                let known = |guard: &Proposition| facts.pure_known_available(guard);
                let Some((proof, stated)) = Self::state_selected_arms(input, &selected, &known)?
                else {
                    return Ok(None);
                };
                let mut sources = premises.to_vec();
                sources.extend(stated);
                (proof, sources)
            }
        };
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        let selected_goal = proof.goal().is_some_and(|goal| {
            sources
                .iter()
                .any(|source| selected_premise_contains_goal(&source.kernel, goal))
        });
        // A source can state the goal only up to normalization: `if == y` and
        // `y == other_if` both reduce to `y == y`. `close()` may not see that.
        if selected_goal
            && let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(closed));
        }
        if Self::known_bridge_using(&proof, &sources)?
            || proof
                .goal()
                .is_some_and(crate::kernel::proof::fact_reasoning::computes_leaf)
        {
            return proof.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        if let Some(operands) = proof
            .goal_spelling()
            .as_ref()
            .and_then(equality_before_common_conversion)
            && let Some(closed) = attempt::candidate_outcome(
                proof
                    .driver()
                    .apply_step(have(operands, vec![ProofStep::CloseByFact]))
                    .and_then(|stated| stated.driver().apply_step(ProofStep::CloseByFact)),
            )?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_integer_composition_using(&proof, &sources)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_widened_unsigned_sum_using(&proof, &sources)? {
            return Ok(Some(closed));
        }
        Self::try_signed_interval_using(&proof, &sources)
    }

    /// States each premise that reads an `if` whose guard is decided again
    /// with the selected arm in its place: from
    /// `(if 1 == 1 { y as int64 } else { x }) == 5i64`, the fact
    /// `(y as int64) == 5i64`. The routes that read a premise through a
    /// conversion or an operation do not look through an `if`. `None` when
    /// no premise has one.
    fn state_selected_arms(
        input: &Proof<'a>,
        premises: &[Proposition],
        known: &dyn Fn(&Proposition) -> bool,
    ) -> Result<Option<(Proof<'a>, Vec<CitedPremise>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("state_selected_arms");
        let mut proof = input.clone();
        let mut stated = Vec::new();
        let mut remaining = 4096;
        for premise in premises {
            if !proof.facts().listed_premise_available(premise, &[], false) {
                continue;
            }
            let mathematical = integer_affine_claim(premise).is_some()
                && !matches!(premise, Proposition::ConditionIs(condition, _)
                    if condition.operand_view().comparison().is_some());
            // Raised from the kernel term, so a branch converted to the
            // type of the `if` is written with its conversion.
            let Some(mut claim) = proof.structural_proposition_candidate(premise) else {
                continue;
            };
            while let Some((next, claimed)) =
                Self::state_selected_arm(&proof, &claim, mathematical, known, &mut remaining)?
            {
                proof = next;
                claim = claimed;
                stated.push(proof.cite_premise(claim.clone(), "selected arm")?);
            }
        }
        Ok((!stated.is_empty()).then_some((proof, stated)))
    }

    /// One step of [`Self::state_selected_arms`]: `claim`, an available
    /// fact, stated with one decided `if` replaced by its arm.
    fn state_selected_arm(
        proof: &Proof<'a>,
        claim: &SyntaxProposition,
        mathematical: bool,
        known: &dyn Fn(&Proposition) -> bool,
        remaining: &mut usize,
    ) -> Result<Option<(Proof<'a>, SyntaxProposition)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("state_selected_arm");
        let SyntaxProposition::Comparison { left, right, .. } = claim else {
            return Ok(None);
        };
        let candidates = conditional_candidates(left, right, mathematical, remaining)
            .map_err(|message| proof.step_error(message))?;
        for (expression, _) in candidates {
            let SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } = expression
            else {
                unreachable!("conditional candidate");
            };
            for (guard, arm) in [
                (condition.as_ref().clone(), then_branch),
                (SyntaxProposition::Not(condition.clone()), else_branch),
            ] {
                let guard =
                    proof.lower_cited_surface_proposition(&guard, "conditional premise guard")?;
                if !known(&guard) && !crate::surface::planning::solve::computes_with_known(&guard) {
                    continue;
                }
                let selected = eq(expression.clone(), arm.as_ref().clone());
                let Some(next) =
                    crate::surface::lowering::rewrite_click_proposition_by_surface_equality(
                        claim, &selected,
                    )
                else {
                    continue;
                };
                // `if == arm` stays inside the `have` that uses it: beside
                // the claim it would only be one more fact to search. The
                // rewrite puts the `if` back, which gives the claim itself.
                let restore = eq(arm.as_ref().clone(), expression.clone());
                let established = attempt::candidate_outcome(proof.driver().apply_step(have(
                    next.clone(),
                    vec![
                        have(selected, vec![ProofStep::CloseByFact]),
                        ProofStep::Rewrite(restore),
                        ProofStep::CloseByFact,
                    ],
                )))?;
                if let Some(proof) = established {
                    return Ok(Some((proof, next)));
                }
            }
        }
        Ok(None)
    }

    /// The last strategy of `close()`: states the connected facts that read
    /// a decided `if` through a conversion with its arm, then closes the goal from them.
    pub(in crate::surface::proof) fn try_conditional_premises(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_conditional_premises");
        /// The most connected facts this strategy restates.
        const MAX_CONDITIONAL_PREMISES: usize = 16;
        if SolveFallbackScope::active(SolveFallback::ConnectedFacts)
            || SolveFallbackScope::active(SolveFallback::ArithmeticSubgoal)
        {
            return Ok(None);
        }
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ConditionalPremise) else {
            return Ok(None);
        };
        let premises =
            crate::kernel::search::proposition_search::connected_premises_with_converted_conditionals(
                input.facts().assumptions(),
                goal,
            )
            .into_iter()
            .take(MAX_CONDITIONAL_PREMISES)
            .collect::<Vec<_>>();
        let known = |guard: &Proposition| input.facts().pure_known_available(guard);
        let Some((proof, stated)) = Self::state_selected_arms(input, &premises, &known)? else {
            return Ok(None);
        };
        // A premise that still reads an undecided `if` tells the other
        // strategies nothing new: searching again would only cost a miss.
        if stated.iter().all(|stated| {
            crate::kernel::search::proposition_search::reads_converted_conditional(&stated.kernel)
        }) {
            return Ok(None);
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        Self::try_solve_closure(&proof)
    }

    /// Prove an order bound by checking its two selected arms. Try one
    /// written guard and close each branch from its explicit evidence.
    pub(super) fn try_conditional_bound_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_conditional_bound_using");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let Some((guard, equations)) =
            conditional_in_order(goal).map_err(|message| input.step_error(message))?
        else {
            return Ok(None);
        };
        let Some(condition) = input.structural_proposition_candidate(&guard) else {
            return Ok(None);
        };
        let Some((mut proof, split, ids)) =
            attempt::candidate_outcome(input.split_focused_if_kernel(guard.clone()))?
        else {
            return Ok(None);
        };
        let marker = proof.checkpoint();
        let mut sources = premises.to_vec();
        let Proposition::ConditionIs(predicate, truth) = &guard else {
            unreachable!("a conditional guard is a condition");
        };
        let negation = Proposition::condition_is(predicate.clone(), !*truth);
        let guards = [
            (guard, condition.clone()),
            (
                negation,
                SyntaxProposition::Not(Box::new(condition.clone())),
            ),
        ];
        for ((id, kernel), (guard, written_guard)) in ids.into_iter().zip(equations).zip(guards) {
            let branch = proof.focus_branch(id)?;
            let Some(spelling) = branch.structural_proposition_candidate(&kernel) else {
                return Ok(None);
            };
            let equality = CitedPremise { kernel, spelling };
            let stated = branch
                .driver()
                .open_have_kernel(equality.kernel.clone(), equality.spelling.clone())?
                .driver()
                .apply_step(ProofStep::CloseByFact)?
                .join()?;
            let rewritten = stated.driver().apply_cited_rewrite(&equality)?;
            sources.extend([
                CitedPremise {
                    kernel: guard,
                    spelling: written_guard,
                },
                equality,
            ]);
            proof = if let Some(goal) = rewritten.goal() {
                let listed = || {
                    sources.iter().any(|source| {
                        selected_premise_contains_goal(&source.kernel, goal)
                            && rewritten.facts().listed_premise_available(
                                &source.kernel,
                                &[],
                                false,
                            )
                    })
                };
                if !crate::surface::planning::solve::computes_with_known(goal)
                    && !listed()
                    && !Self::known_bridge_using(&rewritten, &sources)?
                {
                    return Ok(None);
                }
                rewritten.driver().apply_step(ProofStep::CloseByFact)?
            } else {
                rewritten
            };
            sources.truncate(premises.len());
        }
        attempt::candidate_outcome(proof.join_focused_if(&marker, split, ids, condition))
    }
}

#[cfg(test)]
mod widened_sum_tests {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    fn replay(source: &str, c: &[(&str, &str)], label: &str) {
        let expanded = expand_c_claim_source_by_label(
            source,
            c,
            &crate::surface::claim_labels::claim(source, c, label),
        )
        .unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, c))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: widened unsigned sums with strict expansion replay"]
    fn widened_unsigned_sums_expand_without_normalize() {
        for (parameters, bounds, goal) in [
            (
                "a: uint32, b: uint32",
                "a <= 10u32; b <= 20u32;",
                "a as int64 + b as int64 <= 30i64",
            ),
            (
                "a: uint32, b: uint32",
                "",
                "a as int64 + b as int64 <= 8589934590i64",
            ),
            (
                "a: uint32, b: uint8",
                "a <= 4294967040u32;",
                "a as int64 + b as int64 <= 4294967295i64",
            ),
            (
                "a: uint8, b: uint8",
                "",
                "a as int64 + b as int64 <= 510i64",
            ),
            (
                "a: uint16, b: uint16",
                "",
                "a as int64 + b as int64 <= 131070i64",
            ),
            ("a: uint32", "a <= 10u32;", "a as int64 + 7i64 <= 17i64"),
            (
                "a: uint32, b: uint32",
                "a <= 10u32; b <= 20u32;",
                "to_integer(a as int64 + b as int64) <= 30",
            ),
            (
                "a: uint32, b: uint32",
                "31u32 <= a;",
                "not (a as int64 + b as int64 <= 30i64)",
            ),
        ] {
            let requires = bounds
                .split(';')
                .filter(|p| !p.trim().is_empty())
                .map(|p| format!("requires {p};"))
                .collect::<String>();
            let arguments = bounds.trim_end_matches(';').replace(';', ",");
            for tactic in [format!("deduce({arguments});"), "close();".into()] {
                let source = format!(
                    "theorem widened({parameters}) {{ {requires} ensures {goal} by {{ {tactic} }} }}"
                );
                replay(&source, &[], "ensures");
            }
        }
        let c = "long add_byte(unsigned sum, unsigned char byte) { unsigned word = (unsigned)byte; long wide = (long)sum + (long)word; return wide; }";
        let source = r#"verifying "wide.c";
            int64 add_byte(uint32 sum, uint8 byte) {
                requires sum <= 4294967040u32;
                ensures result <= 4294967295i64 by {
                    step_until(function.exit);
                    deduce((byte as uint32) <= 255u32, sum <= 4294967040u32);
                }
            }"#;
        replay(source, &[("wide.c", c)], "ensures");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: widened unsigned sum refusal controls"]
    fn widened_unsigned_sums_require_the_selected_bounds() {
        for (bounds, goal, selected) in [
            (
                "requires a <= 10u32; requires b <= 20u32;",
                "a as int64 + b as int64 <= 30i64",
                "a <= 10u32",
            ),
            (
                "requires a <= 10u32; requires b <= 20u32;",
                "a as int64 + b as int64 <= 29i64",
                "a <= 10u32, b <= 20u32",
            ),
            ("", "a as int64 + b as int64 <= 8589934589i64", ""),
        ] {
            let source = format!(
                "theorem bad(a: uint32,b: uint32) {{ {bounds} ensures {goal} by {{ deduce({selected}); }} }}"
            );
            assert!(verify_c_sources(&source, &[]).is_err(), "{source}");
        }
    }
}

#[cfg(test)]
mod nested_conditional_tests {
    #[cfg(not(feature = "fast-gate"))]
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: nested conditional expansion and strict replay"]
    fn nested_conditionals_expand_without_normalize() {
        let mut failures = Vec::new();
        for (parameters, bounds, goal) in [
            (
                "flag: Bool, x: Integer, y: Integer",
                "flag; x <= 5;",
                "(if flag {x} else {y}) + 3 <= 8",
            ),
            (
                "flag: Bool, x: Integer, y: Integer",
                "not flag; y <= 5;",
                "3 * (if flag {x} else {y}) <= 15",
            ),
            (
                "flag: Bool, x: int32, y: int32",
                "flag; x <= 5;",
                "to_integer(if flag {x} else {y}) + 3 <= 8",
            ),
            (
                "flag: Bool, x: int32, y: int32",
                "flag;",
                "to_integer((if flag {x} else {y}) as int64) == to_integer(x)",
            ),
            (
                "flag: Bool, x: int32, y: int32",
                "flag; 0 <= x; x <= 5; defined((if flag {x} else {y}) + 1);",
                "to_integer((if flag {x} else {y}) + 1) <= 6",
            ),
            (
                "flag: Bool, inner: Bool, x: Integer, y: Integer",
                "flag; not inner; y <= 5;",
                "(if flag {if inner {x} else {y}} else {0}) + 3 <= 8",
            ),
            (
                "flag: Bool, inner: Bool, x: Integer, y: Integer",
                "flag; inner; x <= 5; y <= 5;",
                "(if flag {x} else {0}) + (if inner {y} else {0}) <= 10",
            ),
            (
                "flag: Bool, inner: Bool, x: Integer",
                "flag; inner; x <= 5;",
                "3 + (if flag {x} else {0}) <= ((if inner {8} else {0}) : Integer)",
            ),
            (
                "flag: Bool, x: uint32, y: uint32",
                "flag; x <= 10u32;",
                "(if flag {x} else {y}) as int64 + 1i64 <= 11i64",
            ),
            (
                "flag: Bool",
                "flag;",
                "truncating_quotient(if flag {7} else {9}, 2) == 3",
            ),
            (
                "flag: Bool",
                "flag;",
                "3 + (if flag {4} else {truncating_quotient(1, 0)}) == 7",
            ),
            (
                "flag: Bool, x: Integer",
                "flag; x <= 5;",
                "not ((if flag {x} else {0}) + 3 > 8)",
            ),
        ] {
            let requirements = bounds
                .split(';')
                .filter(|p| !p.trim().is_empty())
                .map(|p| format!("requires {p};"))
                .collect::<String>();
            let arguments = bounds.trim_end_matches(';').replace(';', ",");
            for tactic in [format!("deduce({arguments});"), "close();".into()] {
                let source = format!(
                    "theorem nested({parameters}) {{ {requirements} ensures {goal} by {{ {tactic} }} }}"
                );
                if std::panic::catch_unwind(|| {
                    let expanded = expand_c_claim_source_by_label(
                        &source,
                        &[],
                        &crate::surface::claim_labels::claim(&source, &[], "ensures"),
                    )
                    .unwrap_or_else(|e| panic!("{}\n{source}", e.message()));
                    assert!(!expanded.contains("normalize("), "{source}\n{expanded}");
                    assert!(!expanded.contains("solve("), "{expanded}");
                    without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                        .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
                })
                .is_err()
                {
                    failures.push(source);
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: nested conditional guard and type refusal controls"]
    fn nested_conditionals_preserve_selected_guards_and_arm_domains() {
        for source in [
            "theorem bad(flag: Bool,x: Integer,y: Integer) {requires flag; requires x<=5; ensures (if flag{x}else{y})+3<=8 by {deduce(x<=5);}}",
            "theorem bad(flag: Bool,inner: Bool,x: Integer,y: Integer) {requires flag; requires inner; requires x<=5; ensures (if flag{if inner{x}else{y}}else{0})+3<=8 by {deduce(flag,x<=5);}}",
            "theorem bad(flag: Bool) {requires flag; ensures to_integer((if flag{4294967295u32}else{0u32}) as int64)==-1 by {deduce(flag);}}",
            "theorem bad(flag: Bool) {requires flag; ensures (if flag{1}else{3})+3==6 by {deduce(flag);}}",
        ] {
            crate::surface::parse(source).unwrap();
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
        let source = r#"theorem bad(flag: Bool, a: uint64, d: uint64) {
            requires flag; requires d == 64u64;
            ensures to_integer(if flag {a << d} else {0u64}) == 0 by {
                deduce(flag, d == 64u64);
            }
        }"#;
        crate::surface::parse(source).unwrap();
        assert!(verify_c_sources(source, &[]).is_err());
    }
}

#[cfg(test)]
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: Boolean and constructor conditional expansion and strict replay"]
fn non_numeric_conditional_arms_expand_without_normalize() {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    let prelude =
        "spec enum Choice { Missing, Present(int32), } spec enum Wrapper { Wrap(Choice), }";
    for (parameters, premises, goal) in [
        (
            "g: Bool, a: Bool, b: Bool",
            "g == true;",
            "(if g { a } else { b }) == a",
        ),
        (
            "g: Bool",
            "g == false;",
            "(if g { true } else { false }) == false",
        ),
        (
            "g: Bool, a: Bool",
            "g == true; a == true;",
            "(if g { a } else { false }) == true",
        ),
        (
            "g: Bool, h: Bool, a: Bool, b: Bool, c: Bool",
            "g == true; h == false;",
            "(if g { if h { a } else { b } } else { c }) == b",
        ),
        (
            "g: Bool, x: int32",
            "g == true;",
            "(if g { Choice::Present(x) } else { Choice::Missing }) == Choice::Present(x)",
        ),
        (
            "g: Bool, x: int32",
            "g == false;",
            "Choice::Missing == (if g { Choice::Present(x) } else { Choice::Missing })",
        ),
        (
            "g: Bool, h: Bool, x: int32, y: int32",
            "g == true; h == false;",
            "(if g { if h { Choice::Present(x) } else { Choice::Present(y) } } else { Choice::Missing }) == Choice::Present(y)",
        ),
        (
            "g: Bool, x: int32",
            "g == true;",
            "Wrapper::Wrap(if g { Choice::Present(x) } else { Choice::Missing }) == Wrapper::Wrap(Choice::Present(x))",
        ),
    ] {
        let requirements = premises
            .split(';')
            .filter(|p| !p.trim().is_empty())
            .map(|p| format!("requires {};", p.trim()))
            .collect::<String>();
        let arguments = premises.trim_end_matches(';').replace(';', ",");
        for tactic in [format!("deduce({arguments});"), "close();".into()] {
            let source = format!(
                "{prelude} theorem selected({parameters}) {{ {requirements} ensures {goal} by {{ {tactic} }} }}"
            );
            let expanded = expand_c_claim_source_by_label(
                &source,
                &[],
                &crate::surface::claim_labels::claim(&source, &[], "ensures"),
            )
            .unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
            assert!(!expanded.contains("normalize("), "{expanded}");
            assert!(!expanded.contains("solve("), "{expanded}");
            without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
        }
    }

    for claim in [
        "theorem omitted(g: Bool, a: Bool, b: Bool) { requires g == true; ensures (if g { a } else { b }) == a by { deduce(); } }",
        "theorem omitted(g: Bool, x: int32) { requires g == true; ensures (if g { Choice::Present(x) } else { Choice::Missing }) == Choice::Present(x) by { deduce(); } }",
        "theorem wrong(g: Bool, x: int32) { requires g == true; ensures (if g { Choice::Present(x) } else { Choice::Missing }) == Choice::Missing by close(); }",
    ] {
        let source = format!("{prelude} {claim}");
        crate::surface::parse(&source).expect("conditional refusal should parse");
        assert!(verify_c_sources(&source, &[]).is_err(), "{source}");
    }
}
