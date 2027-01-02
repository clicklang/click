//! Discovery over Surface proof presentations; semantic state remains in ProofObject.
use super::*;
use crate::surface::proof::smart_closures::CitedPremise;

/// A selected fact has a kernel identity. For an unchanged read,
/// `old(x) == old(x)` just selects which observation to preserve.
/// It is neither an assumption nor a new fact to look up.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum TransportSource<'p> {
    Selected(&'p CitedPremise),
    EarlierRead,
}

/// Runs `step_until` as ordinary steps on one checked path, refusing
/// where it would have to split. The returned fact
/// list is only the prefix's output delta; scope adapters use it to
/// retain facts introduced inside their owned representation.
pub(in crate::surface::proof) fn execute_until<'a>(
    proof: &Proof<'a>,
    point: &ExecutionPoint,
) -> Result<Option<(Proof<'a>, Vec<Proposition>)>, ClickError> {
    let target = match point {
        ExecutionPoint::BackEdge(loop_index) => {
            return execute_until_back_edge(proof, *loop_index);
        }
        ExecutionPoint::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Function,
            kind: ProgramPointKind::Entry,
        }) => {
            let frontier = &proof
                .execution()
                .ok_or_else(|| proof.step_error("`step_until` requires an execution proof"))?
                .core
                .frontier;
            if frontier.is_at_function_entry() {
                return Ok(Some((proof.clone(), Vec::new())));
            }
            return Err(proof.step_error("`step_until(function.entry)` cannot move backward"));
        }
        ExecutionPoint::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Function,
            kind: ProgramPointKind::Exit,
        }) => {
            if proof.is_at_function_exit() {
                return Ok(Some((proof.clone(), Vec::new())));
            }
            StepUntilTarget::FunctionExit
        }
        ExecutionPoint::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Entry,
        }) => StepUntilTarget::Region(proof.resolve_statement_target(region)?),
        ExecutionPoint::ProgramPoint(_) => {
            return Err(proof.step_error("`step_until` cannot reach this program point"));
        }
    };
    if let StepUntilTarget::Region(target) = target {
        let Some(current) = proof.current_statement_index()? else {
            return Err(proof.step_error(format!(
                "`step_until({})` cannot run after execution already reached function exit",
                crate::surface::diagnostics::describe_execution_point(point)
            )));
        };
        if target < current {
            return Err(proof.step_error(format!(
                "`step_until({})` cannot move backward from region({current})",
                crate::surface::diagnostics::describe_execution_point(point)
            )));
        }
        if target == current || proof.is_at_try_starting_with(target) {
            // Reaching the requested frontier is success, including inside
            // a proof branch or resource scope. `None` means unsupported to
            // those drivers and incorrectly declines a valid no-op.
            return Ok(Some((proof.clone(), Vec::new())));
        }
    }
    if crate::surface::proof::implicit_solve_scope::checked_only() {
        return Err(proof.step_error("checked-only verification forbids step_until from advancing execution; write its execution steps explicitly"));
    }
    crate::surface::proof::ProofSearch::try_execute_until_descendant(proof, target)
}

fn execute_until_back_edge<'a>(
    proof: &Proof<'a>,
    loop_index: Option<usize>,
) -> Result<Option<(Proof<'a>, Vec<Proposition>)>, ClickError> {
    let frontier = &proof
        .execution()
        .ok_or_else(|| proof.step_error("`loop.back_edge` requires a loop preservation frontier"))?
        .core
        .frontier;
    if !frontier.in_loop_body
        || frontier.region != crate::kernel::proof::ExecutionRegionKind::LoopBody
    {
        return Err(proof.step_error("`loop.back_edge` requires the current loop preservation region; it cannot select a branch arm boundary"));
    }
    if let Some(loop_index) = loop_index {
        let preserved = match proof.context.as_ref() {
            ProofContext::Execution(context) => context
                .constants
                .invariant_body_context
                .as_ref()
                .map(|body| body.loop_index),
            _ => None,
        };
        if preserved != Some(loop_index) {
            let current = preserved
                .map(|index| format!("; this preservation region is `loop({index})`'s"))
                .unwrap_or_default();
            return Err(proof.step_error(format!(
                "`loop({loop_index}).back_edge` names the back edge of the `loop({loop_index})` preservation region{current}"
            )));
        }
    }
    if at_back_edge(proof)? {
        return Ok(Some((proof.clone(), Vec::new())));
    }
    if crate::surface::proof::implicit_solve_scope::checked_only() {
        return Err(proof.step_error("checked-only verification forbids implicit back-edge execution; write its execution steps explicitly"));
    }
    crate::surface::proof::ProofSearch::try_execute_to_back_edge_descendant(proof)
}

fn at_back_edge(proof: &Proof<'_>) -> Result<bool, ClickError> {
    let frontier = &proof
        .execution()
        .ok_or_else(|| proof.step_error("execution proof lost its semantic frontier"))?
        .core
        .frontier;
    if frontier.region != crate::kernel::proof::ExecutionRegionKind::LoopBody {
        return Err(proof.step_error("`loop.back_edge` cannot finish a nested branch or loop region; prove that region separately"));
    }
    if frontier.is_at_region_boundary() {
        if frontier.loop_control.is_exit() {
            return Err(
                proof.step_error("`loop.back_edge` reached a loop exit instead of the back edge")
            );
        }
        return Ok(true);
    }
    if frontier.is_at_function_exit() {
        return Err(
            proof.step_error("`loop.back_edge` reached function exit instead of the back edge")
        );
    }
    Ok(false)
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    fn try_execute_until_descendant(
        search_input: &Proof<'a>,
        target: StepUntilTarget,
    ) -> Result<Option<(Proof<'a>, Vec<Proposition>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execute_until_descendant");
        let mut introduced_facts = Vec::new();
        let Some(proof) = crate::surface::proof::ProofSearch::try_focused_execute_to_exit_within(
            search_input,
            Vec::new(),
            &mut BTreeSet::new(),
            &mut 0,
            Some(&mut introduced_facts),
            Some(target),
        )?
        else {
            return Ok(None);
        };
        Ok(Some((proof, introduced_facts)))
    }

    /// Finish only the current preservation region. Every advance is an
    /// ordinary checked step; reaching the boundary grants no invariant or
    /// termination authority. Refuse branch splits and non-back-edge exits.
    fn try_execute_to_back_edge_descendant(
        search_input: &Proof<'a>,
    ) -> Result<Option<(Proof<'a>, Vec<Proposition>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execute_to_back_edge_descendant");
        let mut proof = search_input.clone();
        let mut facts = Vec::new();
        let mut steps = 0;
        loop {
            proof.charge_execute_step(&mut steps, 0)?;
            proof = proof.driver().apply_step(ProofStep::Step)?;
            facts.extend(proof.added_facts().iter().cloned());
            if at_back_edge(&proof)? {
                return Ok(Some((proof, facts)));
            }
        }
    }

    /// Runs the implicit tail to function exit on checked descendants: one
    /// statement step at a time, splitting at C branches, call outcomes, and
    /// path cases. A partial path is discarded unless it reaches function
    /// exit. The returned fact list is the top-level advances' output delta.
    pub(in crate::surface::proof) fn try_execute_to_exit_descendant(
        search_input: &Proof<'a>,
    ) -> Result<Option<(Proof<'a>, Vec<Proposition>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execute_to_exit_descendant");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return Err(search_input.step_error("checked-only verification forbids implicit execution; write its execution steps explicitly"));
        }
        if search_input.is_at_function_exit() {
            return Ok(None);
        }
        // The statement steps below are the implicit tail's, and a refusal
        // names the step that refused; the returned descendant carries this
        // proof's own context again, so checkpoints taken before it still
        // apply.
        let proof = search_input.with_execution_step_tactic_name("step()");
        // Retrying a refused statement is bounded by the owning smart
        // operation: one retained-have attempt per distinct requirement
        // identity. The set follows this immutable search, rather than a
        // process-global cache, so unrelated proofs cannot affect it.
        let mut retried_requirements = BTreeSet::new();
        let mut introduced_facts = Vec::new();
        let Some(proof) = crate::surface::proof::ProofSearch::try_focused_execute_to_exit_within(
            &(proof),
            Vec::new(),
            &mut retried_requirements,
            &mut 0,
            Some(&mut introduced_facts),
            None,
        )?
        else {
            return Ok(None);
        };
        Ok(Some((
            proof.with_context_of(search_input),
            introduced_facts,
        )))
    }

    /// Returns the already-checked function-exit descendant selected by the
    /// implicit tail's search.
    pub(in crate::surface::proof) fn try_execute_to_exit(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execute_to_exit");
        Ok(
            crate::surface::proof::ProofSearch::try_execute_to_exit_descendant(search_input)?
                .map(|(proof, _)| proof),
        )
    }

    /// Searches explicit premise forms for one fixed-state fact transport.
    ///
    /// Every candidate is checked by applying the corresponding proof step
    /// to this immutable root. Failed descendants are discarded. Return
    /// the checked successor so callers reuse its ordinary proof.
    pub(in crate::surface::proof) fn try_fixed_state_fact_transport(
        search_input: &Proof<'a>,
        source: TransportSource<'_>,
        target: &CitedPremise,
        candidates: impl IntoIterator<Item = CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_fixed_state_fact_transport");
        let result_aware = matches!(search_input.context.as_ref(), ProofContext::FixedState(_))
            || search_input.focused_outcome_data().is_some()
            || search_input
                .execution_proposition_fixed_state_view()
                .is_some();
        if !result_aware {
            return Err(search_input.step_error(
                "fact-transport search requires a fixed-state proof, focused outcome goal, or execution proposition scope",
            ));
        }
        crate::surface::proof::ProofSearch::try_fact_transport_from_candidates(
            search_input,
            source,
            target,
            candidates,
        )
    }

    /// Close an explicitly selected historical equality inside an execution
    /// proposition scope by retaining the separation and preservation proof.
    pub(in crate::surface::proof) fn try_execution_proposition_read_preservation(
        search_input: &Proof<'a>,
        source: &SyntaxProposition,
        target: &SyntaxProposition,
        point_limit: usize,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execution_proposition_read_preservation");
        if search_input
            .execution_proposition_fixed_state_view()
            .is_none()
        {
            return Ok(None);
        }
        if let Some(proof) =
            Self::try_indexed_read_preservation(search_input, target, point_limit, true)?
        {
            return Ok(Some(proof));
        }
        Self::try_recorded_footprint_preservation(search_input, source, target)
    }

    /// Search for an ordinary proof from explicitly selected facts.
    pub(in crate::surface::proof) fn try_fact_transport_from_candidates(
        search_input: &Proof<'a>,
        source: TransportSource<'_>,
        target: &CitedPremise,
        candidates: impl IntoIterator<Item = CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_fact_transport_from_candidates");
        check_verification_deadline()?;
        if search_input.goal() == Some(&target.kernel) {
            return Self::fact_transport_candidate_search(search_input, source, target, candidates);
        }
        // A frontier may request a fact instead of closing the focus.
        // Fork once for the checked target, before trying any alternatives.
        let Some(scope) = attempt::candidate_outcome(
            search_input
                .driver()
                .open_have_kernel(target.kernel.clone(), target.spelling.clone()),
        )?
        else {
            return Ok(None);
        };
        let Some(done) =
            Self::fact_transport_candidate_search(scope.body(), source, target, candidates)?
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(scope.driver().with_checked_body(done).join())
    }

    /// Construct a proof from the named candidates and the retained execution
    /// evidence. Every successful route records ordinary proof steps.
    pub(in crate::surface::proof) fn fact_transport_candidate_search(
        search_input: &Proof<'a>,
        source: TransportSource<'_>,
        target: &CitedPremise,
        candidates: impl IntoIterator<Item = CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("fact_transport_candidate_search");
        if crate::instrumentation::replay_forbids_discovery("fact transport search") {
            return Err(search_input.step_error("fact transport discovery needs explicit premises"));
        }
        check_verification_deadline()?;
        let earlier;
        let (source, source_fact) = match source {
            TransportSource::Selected(fact) => (&fact.spelling, Some(&fact.kernel)),
            TransportSource::EarlierRead => {
                let Some(spelling) = old_reflexive_transport_source(&target.spelling) else {
                    return Ok(None);
                };
                earlier = spelling;
                (&earlier, None)
            }
        };
        let target = &target.spelling;
        if source_fact.is_none_or(|fact| search_input.facts().pure_known_available(fact))
            && let Some(proof) = attempt::candidate_outcome(
                search_input.driver().apply_step(ProofStep::CloseByFact),
            )?
        {
            return Ok(Some(proof));
        }
        if let Some(proof) =
            Self::try_recorded_footprint_preservation(search_input, source, target)?
        {
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_history_indexed_equalities(search_input, source, target)? {
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_struct_field_store_bridge(search_input, target, false)? {
            return Ok(Some(proof));
        }
        let mut selected = Vec::new();
        for candidate in candidates {
            check_verification_deadline()?;
            crate::instrumentation::record_deterministic_work(1);
            selected.push(candidate);
        }
        Self::try_direct_selected_fact_transport(
            search_input,
            source,
            target,
            &selected,
            source_fact,
        )
    }
}
