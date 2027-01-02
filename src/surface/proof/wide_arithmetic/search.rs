//! Carry selected machine operands into exact Integer arithmetic.
use super::*;

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Closes a `uint64` or `int64` order goal from the listed premises
    /// through their Integer observations. `Err(None)` is any other goal,
    /// which is left to the certificate families; `Err(Some(reason))` is a
    /// 64-bit order goal this route could not prove, with the step that
    /// stopped it.
    pub(in crate::surface::proof) fn try_wide_arithmetic_using(
        search_input: &Proof<'a>,
        surface_premises: &[CitedPremise],
    ) -> Result<Proof<'a>, Option<String>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_wide_arithmetic_using");
        // The caller wraps a refusal in the original arithmetic step's
        // diagnostic. Preserve bridge failures with raw summaries: rendering
        // their nested goals/premises here would embed a second diagnostic
        // inside that summary (and violate ClickError's debug invariant).
        let Some(_scope) = BridgeScope::enter() else {
            return Err(None);
        };
        let goal = search_input.goal();
        if let Some(carrier) = goal.and_then(|goal| match goal {
            Proposition::ConditionIs(_, true) => Carrier::of_order_goal(goal),
            _ => None,
        }) {
            // A `uint32` order this route misses keeps the certificate
            // families' refusal, which names the listed premises.
            if carrier == Carrier::UInt32 {
                return crate::surface::proof::ProofSearch::wide_arithmetic_with(
                    search_input,
                    carrier,
                    surface_premises,
                )
                .map_err(|_| None);
            }
            return crate::surface::proof::ProofSearch::wide_arithmetic_with(
                search_input,
                carrier,
                surface_premises,
            );
        }
        // An equality does not say which 64-bit type it compares, since
        // the two share one equality. A listed order premise does, and so
        // does a typed literal; with neither, the unsigned reading is
        // tried and then the signed one.
        if goal.and_then(Proposition::machine_comparison_kind)
            != Some((MachineIntegerType::Int64, CompareRelation::Equal, true))
        {
            return Err(None);
        }
        let goal_spelling = search_input.goal_spelling();
        if !goal_spelling
            .as_ref()
            .and_then(native_relation_parts)
            .is_some_and(|(left, right, ..)| linear(&left) && linear(&right))
        {
            return Err(None);
        }
        let written = |proposition: &SyntaxProposition| {
            relation_parts(proposition)
                .and_then(|(lower, upper, ..)| literal_carrier(&lower).or(literal_carrier(&upper)))
        };
        let stated = surface_premises
            .iter()
            .find_map(|premise| Carrier::of(&premise.kernel))
            .or_else(|| goal_spelling.as_ref().and_then(written))
            .or_else(|| {
                surface_premises
                    .iter()
                    .find_map(|premise| written(&premise.spelling))
            });
        if let Some(carrier) = stated {
            return crate::surface::proof::ProofSearch::wide_arithmetic_with(
                search_input,
                carrier,
                surface_premises,
            );
        }
        let unsigned = match crate::surface::proof::ProofSearch::wide_arithmetic_with(
            search_input,
            Carrier::UInt64,
            surface_premises,
        ) {
            Ok(proof) => return Ok(proof),
            Err(reason) => reason,
        };
        let signed = match crate::surface::proof::ProofSearch::wide_arithmetic_with(
            search_input,
            Carrier::Int64,
            surface_premises,
        ) {
            Ok(proof) => return Ok(proof),
            Err(reason) => reason,
        };
        match (unsigned, signed) {
            (Some(unsigned), Some(signed)) => Err(Some(format!(
                "no listed premise says which 64-bit type the equality compares. Read as uint64: {unsigned}. Read as int64: {signed}"
            ))),
            (reason, other) => Err(reason.or(other)),
        }
    }

    /// [`Self::try_wide_arithmetic_using`] for a goal over `carrier`.
    pub(in crate::surface::proof) fn wide_arithmetic_with(
        search_input: &Proof<'a>,
        carrier: Carrier,
        surface_premises: &[CitedPremise],
    ) -> Result<Proof<'a>, Option<String>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("wide_arithmetic_with");
        let ty = carrier.name();
        let describe = crate::surface::diagnostics::describe_contract_expression;
        let spell = crate::surface::printing::source_click_proposition;
        let article = if carrier == Carrier::Int64 { "an" } else { "a" };
        let goal_spelling = search_input.goal_spelling();
        let (goal_lower, goal_upper, goal_relation, goal_forward) = goal_spelling
            .as_ref()
            .and_then(native_relation_parts)
            .ok_or_else(|| Some(format!("the {ty} goal has no source spelling to read")))?;
        // A goal written the other way round, `n > i` or `not (i < n)`, is
        // the bridge's order read from the other side: prove it that way
        // round, then close the written goal from it.
        let goal_lower = carrier.typed_literals(&goal_lower);
        let goal_upper = carrier.typed_literals(&goal_upper);
        let goal = BridgeComparison::new(
            search_input.goal().ok_or(None)?,
            carrier,
            &goal_lower,
            &goal_upper,
            goal_relation,
        )
        .ok_or(None)?;
        if !goal_forward {
            return search_input
                .driver()
                .open_have_kernel(goal.forward.kernel, goal.forward.spelling)
                .and_then(|scope| scope.driver().apply_cited_arithmetic(surface_premises))
                .and_then(|scope| scope.join())
                .and_then(|proof| proof.driver().apply_step(ProofStep::CloseByFact))
                .map_err(|error| Some(error.raw_summary().to_string()));
        }

        let mut proof = search_input.clone();
        // The Integer facts established so far, each an exact premise of
        // the Integer steps that follow.
        let mut facts = Vec::new();
        // What is still to be carried to Integer: a listed order premise,
        // or a sum or difference to observe term by term.
        enum Pending<'p> {
            Premise(&'p CitedPremise, Box<BridgeComparison<'p>>),
            Operation(Box<WideOperation>),
        }
        let mut pending = Vec::new();
        let mut inputs = WideInputs::default();
        for cited in surface_premises {
            let kernel = &cited.kernel;
            let premise = &cited.spelling;
            let equality = kernel.machine_comparison_kind()
                == Some((MachineIntegerType::Int64, CompareRelation::Equal, true));
            // An equality the kernel already holds by identity: a local
            // whose value is the other side, `next == i + 1u64` after
            // `next = i + 1`. It needs no bridge, since both observations
            // are one term, but the sum it names is still to be observed.
            if kernel
                == &Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(true),
                    true,
                )
                && let Some((left, right, Relation::Equal, _)) = relation_parts(premise)
            {
                inputs.identity(search_input, carrier, &left, &right);
                continue;
            }
            if Carrier::of_order_goal(kernel) != Some(carrier) && !equality {
                // An Integer premise is used as it is written. One that
                // compares exact observations still names the sums it
                // observes, which are carried to Integer as a native
                // premise's are.
                if compares_observations(premise)
                    && let Some((left, right, ..)) = native_relation_parts(premise)
                {
                    inputs.comparison(
                        kernel,
                        carrier,
                        &carrier.typed_literals(&left),
                        &carrier.typed_literals(&right),
                    );
                }
                facts.push(cited.clone());
                continue;
            }
            let (lower, upper, relation, _) = native_relation_parts(premise).ok_or(None)?;
            let lower = carrier.typed_literals(&lower);
            let upper = carrier.typed_literals(&upper);
            // An order written the other way round, `i > 0` or `not (i <
            // n)`, is carried below by first restating it the bridge's way
            // round, which `close()` closes from the listed fact.
            if !search_input
                .facts()
                .listed_premise_available(kernel, &[], false)
            {
                return Err(Some(format!(
                    "arithmetic requires an unavailable exact premise: `{}`",
                    spell(premise)
                )));
            }
            let bridge =
                BridgeComparison::new(kernel, carrier, &lower, &upper, relation).ok_or(None)?;
            inputs.operands(bridge.operands, carrier, &lower, &upper);
            pending.push(Pending::Premise(cited, Box::new(bridge)));
        }
        inputs.operands(goal.operands, carrier, &goal_lower, &goal_upper);
        // A value's observation is in its type's range. A sum bounded only
        // by another value, `i + 1` under `i < length`, is shown not to wrap
        // or overflow from that, with no bound on `length` listed, and so is
        // `i - 1` under `0 < i`. One application per value written, and only
        // where a sum or difference could need it, or an equality: `n <= 0`
        // leaves `n == 0` because no `uint64` is below zero.
        // A range is new evidence. Retain what each completed step proved,
        // even when neither endpoint added a new fact to the context.
        let type_range = |proof: &Proof<'a>, atom: &Operand| -> Result<_, ClickError> {
            let [lower, upper] = atom.clone().range(carrier.machine_type());
            let (next, lower) = proof.driver().have_by_fact(lower)?;
            let (next, upper) = next.driver().have_by_fact(upper)?;
            Ok((next, [lower, upper]))
        };
        if !inputs.operations.is_empty() || goal_relation == Relation::Equal {
            for atom in &inputs.atoms {
                if let Ok((next, bounds)) = type_range(&proof, atom) {
                    proof = next;
                    facts.extend(bounds);
                }
            }
        }
        pending.extend(
            inputs
                .operations
                .into_iter()
                .map(|op| Pending::Operation(Box::new(op))),
        );
        let mut stuck = None;
        while !pending.is_empty() {
            let mut remaining = Vec::new();
            let mut progressed = false;
            let mut stuck_on_operation = false;
            stuck = None;
            for item in pending {
                let attempt = match &item {
                    Pending::Premise(premise, bridge) => {
                        let close = |proof: &Proof<'a>, claim: &CitedPremise| {
                            proof
                                .driver()
                                .open_have_kernel(claim.kernel.clone(), claim.spelling.clone())?
                                .driver()
                                .apply_step(ProofStep::CloseByFact)?
                                .join()
                        };
                        let restated = if premise.spelling != bridge.forward.spelling
                            && !compares_observations(&premise.spelling)
                        {
                            close(&proof, &bridge.forward)
                        } else {
                            Ok(proof.clone())
                        };
                        restated
                            .and_then(|proof| close(&proof, &bridge.observation))
                            .map(|proof| (proof, bridge.observation.clone()))
                            .map_err(|error| {
                                format!(
                                    "the premise `{}` could not be carried to Integer order: {}",
                                    spell(&premise.spelling),
                                    error.raw_summary()
                                )
                            })
                    }
                    Pending::Operation(operation) => {
                        let WideOperation {
                            spelling: operation,
                            observed,
                            exact,
                            domain,
                        } = operation.as_ref();
                        let out_of_range = |guard: &SyntaxProposition| {
                            format!(
                                "the listed premises do not show that `{}` stays within {ty} (`{}`); {article} {ty} sum or difference that may leave its range is not the sum or difference of its operands",
                                describe(operation),
                                spell(guard)
                            )
                        };
                        let prove = |proof: &Proof<'a>, proposition: &CitedPremise| {
                            proof
                                .driver()
                                .open_have_kernel(
                                    proposition.kernel.clone(),
                                    proposition.spelling.clone(),
                                )
                                .and_then(|scope| scope.driver().apply_cited_arithmetic(&facts))
                                .and_then(|scope| scope.join())
                                .map_err(|error| {
                                    format!(
                                        "{}: {}",
                                        out_of_range(&proposition.spelling),
                                        error.raw_summary()
                                    )
                                })
                        };
                        // The exact value lies in the type's range, by both
                        // bounds: an unsigned sum does not exceed the type,
                        // an unsigned difference does not go below zero, and
                        // a signed operation is then defined.
                        let [lower, upper] = exact.clone().range(carrier.machine_type());
                        let bounded = prove(&proof, &lower).and_then(|proof| prove(&proof, &upper));
                        // Both bounds of a signed operation's exact value
                        // are its definedness, which they now file as a
                        // fact. Where an operand is itself a sum, being
                        // defined also says that sum is, which is a fact by
                        // now, and `close()` joins the two.
                        let bounded = match domain {
                            None => bounded,
                            Some(domain) => bounded.and_then(|proof| {
                                proof
                                    .driver()
                                    .have_by_fact(domain.clone())
                                    .map(|(proof, _)| proof)
                                    .map_err(|error| {
                                        format!(
                                            "{}: {}",
                                            out_of_range(&upper.spelling),
                                            error.raw_summary()
                                        )
                                    })
                            }),
                        };
                        bounded.and_then(|proof| {
                            proof
                                .driver()
                                .have_by_fact(observed.equal_to(exact))
                                .map_err(|error| {
                                    format!(
                                        "`{}` could not be observed term by term: {}",
                                        describe(operation),
                                        error.raw_summary()
                                    )
                                })
                        })
                    }
                };
                match attempt {
                    Ok((next, fact)) => {
                        proof = next;
                        facts.push(fact);
                        progressed = true;
                        // An observed unsigned sum or difference is itself
                        // a `uint64`, in the type's range. Stating that
                        // gives the Integer step one fact where it would
                        // otherwise need the ranges of every operand.
                        if matches!(carrier, Carrier::UInt64 | Carrier::UInt32)
                            && let Pending::Operation(operation) = &item
                            && let Ok((next, bounds)) = type_range(&proof, &operation.observed)
                        {
                            proof = next;
                            facts.extend(bounds);
                        }
                    }
                    Err(reason) => {
                        // Operations come before the premises that need
                        // them, so the first one left is the one to name.
                        if stuck.is_none()
                            || (matches!(item, Pending::Operation(_)) && !stuck_on_operation)
                        {
                            stuck_on_operation = matches!(item, Pending::Operation(_));
                            stuck = Some(reason);
                        }
                        remaining.push(item);
                    }
                }
            }
            pending = remaining;
            if !progressed {
                break;
            }
        }
        // A sum or premise that could not be carried is left as it is: its
        // observation is then one opaque value to the Integer claim, which
        // may not need to look inside it (`x + 1 < 8` from `x <= 6`, for a
        // compound `x`). If the claim does not follow, the reason reported
        // is the item that could not be carried.
        let uncarried = (!pending.is_empty()).then(|| {
            stuck.unwrap_or_else(|| {
                "the listed premises could not be carried to Integer order".to_string()
            })
        });

        let observed_goal = goal.observation;
        proof = proof.driver().open_have_kernel(observed_goal.kernel, observed_goal.spelling.clone())
            .and_then(|scope| scope.driver().apply_cited_arithmetic(&facts))
            .and_then(|scope| scope.join())
            .map_err(|error| {
                Some(match &uncarried {
                    Some(reason) => format!("{reason}: {}", error.raw_summary()),
                    None => format!(
                        "the goal's Integer reading `{}` does not follow from the listed premises' Integer readings by one Integer arithmetic step, which combines a pair of order premises and at most one more taken whole; state an intermediate fact with `have` first: {}",
                        spell(&observed_goal.spelling),
                        error.raw_summary()
                    ),
                })
            })?;
        // The observed goal is the native goal's own form, so the fact just
        // proved closes it.
        let applied = proof
            .driver()
            .apply_step(ProofStep::CloseByFact)
            .map_err(|error| {
                Some(format!(
                    "the Integer claim could not be carried back: {}",
                    error.raw_summary()
                ))
            })?;
        if applied.is_complete() || applied.goal() != search_input.goal() {
            return Ok(applied);
        }
        crate::surface::proof::ProofSearch::try_direct_logical_closure(&(applied))
            .ok()
            .flatten()
            .ok_or_else(|| Some("the bridged goal did not close".to_string()))
    }
}
