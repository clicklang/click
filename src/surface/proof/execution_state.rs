use super::*;
#[cfg(test)]
thread_local! {
    static SURFACE_LEAF_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
#[cfg(test)]
use crate::persistent::persistent_node_allocations;
#[cfg(test)]
use std::sync::Arc;

/// Identifies the `close_invariants` step of a checked certificate well
/// enough to emit a `click timing:` line for the work its caller does on its
/// behalf: the same claim-relative indices the checked drivers use.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InvariantCloserStep {
    pub(super) tactic_index: usize,
    pub(super) source_index: usize,
    pub(super) statement_index: usize,
}

/// Where a source tactic's expansion is being captured on this path: the
/// deferred capture selected for a post-execution tactic and the C branch
/// choices enclosing it, which the deferred expansion finalizes against
/// after every path has completed.
#[derive(Clone, Default)]
pub(super) struct ExpansionCursor {
    pub(super) deferred_tactic_capture: Option<DeferredTacticCapture>,
    /// Global source occurrences, not local tactic ordinals: a loop body and
    /// its continuation can reuse a local ordinal.
    pub(super) batch_deferred_captures: imbl::OrdMap<usize, DeferredTacticCapture>,
    pub(super) batch_branch_skeleton: Option<Arc<Vec<ProofTactic>>>,
}

/// One arm of a proof `match` as a path-aligned case.
///
/// `source` is the whole `match` as written, shared by every arm of one plan,
/// so paths that took different arms compare it by pointer. The certificate
/// merge rebuilds the `match` from it, replacing each arm that produced paths
/// with their merged certificate and keeping the checked refutation of an
/// arm that produced no contract path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ProofMatchArmCase {
    pub(super) source: Arc<ProofMatch>,
    pub(super) destination: ProofMatchDestination,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ProofMatchDestination {
    Constructor(usize),
    /// Checked constructor prefixes for a shared continuation.
    Continuation(Arc<[Option<ProofCertificate>]>),
}

#[derive(Clone)]
pub(super) struct CaseAssumption {
    pub(super) loop_guard: Option<usize>,
    /// The split's disjunction and whether this is its left arm, separate
    /// from the individual proposition assumed by this path.
    pub(super) disjunction_arm: Option<Arc<(SyntaxProposition, bool)>>,
    pub(super) tactic_index: usize,
    pub(super) condition: SyntaxProposition,
    pub(super) value: bool,
    pub(super) fact: Option<Proposition>,
    /// Set when this case is one arm of a proof `match` rather than one
    /// polarity of a condition.
    pub(super) match_arm: Option<ProofMatchArmCase>,
}

impl CaseAssumption {
    pub(super) fn is_match_continuation(&self) -> bool {
        self.match_arm
            .as_ref()
            .is_some_and(|case| matches!(case.destination, ProofMatchDestination::Continuation(_)))
    }
}

#[derive(Default)]
pub(super) struct ProofCertificateBuilder {
    pub(super) steps: Vec<ProofStep>,
    pub(super) blocker: Option<String>,
    pub(super) path_choices: Vec<SurfacePathChoice>,
}

impl Clone for ProofCertificateBuilder {
    fn clone(&self) -> Self {
        crate::instrumentation::record_deterministic_work(
            self.steps.len() + self.path_choices.len(),
        );
        Self {
            steps: self.steps.clone(),
            blocker: self.blocker.clone(),
            path_choices: self.path_choices.clone(),
        }
    }
}

/// The path's surface record: what the constructed certificate's own check
/// knows in the current state. Planning sinks seed from it and write the anchor
/// back; a proof-level case split records its choice here.
#[derive(Clone, Default)]
pub(super) struct SurfaceRecord {
    /// The statement entry the most recent step recorded, which later
    /// state-qualified facts resolve against.
    pub(super) last_step_entry: Option<ProgramPointRef>,
    pub(super) path_choices: Vec<SurfacePathChoice>,
    pub(super) blocker: Option<String>,
    /// Source facts recorded by checked `have` nodes on this path. A prepared
    /// step carries the suffix added while its prerequisites were proved.
    pub(super) retained_have_facts: PersistentSequence<std::sync::Arc<Proposition>>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct DeferredTacticCapture {
    pub(super) tactic_index: usize,
    pub(super) source_index: usize,
    pub(super) post_execution_index: usize,
    pub(super) branch_skeleton: Arc<Vec<ProofTactic>>,
    pub(super) can_expand_execution_prefix: bool,
}

impl DeferredTacticCapture {
    /// `post_execution_index` of a capture for a tactic nested in a deferred
    /// `if` arm: it matches by tactic index at whatever drained position.
    pub(super) const NESTED: usize = usize::MAX;
}

/// The answer a completed capture already holds: a nested target's own
/// recorded delta, or the flat tactic's.
fn decided_tactic_expansion(
    capture: &ExpansionCapture,
) -> Option<Result<Vec<ProofTactic>, ClickError>> {
    match &capture.nested {
        Some(nested) => nested.result(),
        None => capture.result.clone(),
    }
    .map(|result| result.map_err(ClickError::new))
}

/// The answer when verification succeeded without recording one.
fn undecided_tactic_expansion(
    capture: &ExpansionCapture,
    site: &ProofSite,
    source_index: usize,
) -> Result<Vec<ProofTactic>, ClickError> {
    if capture.dropped_path_occurrence {
        return Ok(Vec::new());
    }
    if let Some(nested) = &capture.nested {
        return Err(ClickError::new(if capture.result.is_some() {
            format!(
                "the selected tactic is written inside the tactic at source tactic {source_index} of {}; that tactic was checked, but no checked step reported the selected tactic's source path {:?}, so its own expansion could not be isolated (a verifier defect: every checked written tactic reports its path); expand the whole claim with `--claim` instead",
                site.description(),
                nested.path
            )
        } else {
            format!(
                "selected {} proof never checked the `have` at source tactic {source_index} that contains the selected tactic",
                site.description()
            )
        }));
    }
    Err(ClickError::new(format!(
        "selected {} proof has no source tactic {source_index}",
        site.description()
    )))
}

pub(in crate::surface) fn capture_program_tactic_expansion(
    click_source: &str,
    c_sources: &[(&str, &str)],
    site: ProofSite,
    source_index: usize,
    nested_path: &[usize],
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_nested_tactic(site.clone(), source_index, nested_path);
    let verification =
        verify_c_sources_with_expansion_capture(click_source, c_sources, &mut capture);
    if let Some(result) = decided_tactic_expansion(&capture) {
        return result;
    }
    match verification {
        Err(error) => {
            match super::tactic_expansion_dependency_context(
                click_source,
                c_sources,
                &site,
                source_index,
            )? {
                Some(context) => Err(error.with_context(format!(
                    "selected tactic expansion failed while checking {context}"
                ))),
                None => Err(error),
            }
        }
        Ok(_) => undecided_tactic_expansion(&capture, &site, source_index),
    }
}

pub(in crate::surface) fn capture_project_tactic_expansion(
    project: &ClickProject,
    inputs: &ProgramInputs<'_>,
    site: ProofSite,
    source_index: usize,
    nested_path: &[usize],
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_nested_tactic(site.clone(), source_index, nested_path);
    let verification = verify_project_with_expansion_capture(project, inputs, &mut capture);
    if let Some(result) = decided_tactic_expansion(&capture) {
        return result;
    }
    verification.and_then(|_| undecided_tactic_expansion(&capture, &site, source_index))
}

/// Captures one tactic's expansion over compiler-prepared inputs.
pub(in crate::surface) fn capture_prepared_tactic_expansion(
    click_source: &str,
    sources: &ProgramSourceContext<'_>,
    site: ProofSite,
    source_index: usize,
    nested_path: &[usize],
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_nested_tactic(site.clone(), source_index, nested_path);
    let verification =
        verify_program_with_expansion_capture_context(click_source, sources, &mut capture);
    if let Some(result) = decided_tactic_expansion(&capture) {
        return result;
    }
    verification.and_then(|_| undecided_tactic_expansion(&capture, &site, source_index))
}

pub(in crate::surface) fn capture_project_proof_site_expansion(
    project: &ClickProject,
    inputs: &ProgramInputs<'_>,
    site: ProofSite,
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_site(site.clone());
    let verification = verify_project_with_expansion_capture(project, inputs, &mut capture);
    retained_proof_site_expansion(capture, verification, &site)
}

/// Captures a whole proof site's expansion over compiler-prepared inputs.
pub(in crate::surface) fn capture_prepared_proof_site_expansion(
    click_source: &str,
    sources: &ProgramSourceContext<'_>,
    site: ProofSite,
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_site(site.clone());
    let verification =
        verify_program_with_expansion_capture_context(click_source, sources, &mut capture);
    retained_proof_site_expansion(capture, verification, &site)
}

fn retained_proof_site_expansion<T>(
    capture: ExpansionCapture,
    verification: Result<T, ClickError>,
    site: &ProofSite,
) -> Result<Vec<ProofTactic>, ClickError> {
    if let Some(result) = capture.result {
        return result.map_err(ClickError::new);
    }
    verification?;
    Err(ClickError::new(format!(
        "verification did not retain a certificate for {}",
        site.description()
    )))
}

pub(in crate::surface) fn capture_program_proof_site_expansion(
    click_source: &str,
    c_sources: &[(&str, &str)],
    site: ProofSite,
) -> Result<Vec<ProofTactic>, ClickError> {
    let mut capture = ExpansionCapture::for_site(site.clone());
    let verification =
        verify_c_sources_with_expansion_capture(click_source, c_sources, &mut capture);
    retained_proof_site_expansion(capture, verification, &site)
}

pub(super) fn record_proof_site_tactic_expansion(
    capture: Option<&mut ExpansionCapture>,
    site: &ProofSite,
    source_index: usize,
    tactics: &[ProofTactic],
) {
    let Some(capture) = capture else {
        return;
    };
    if capture.site != *site {
        return;
    }
    let replaces_from = if capture.batch.is_some() {
        crate::surface::expansion::take_expansion_replaces_from()
    } else {
        None
    };
    let Some(capture) = capture.target_mut(source_index) else {
        return;
    };
    capture.active = true;
    capture.replaces_from = replaces_from.or(capture.replaces_from);
    match &mut capture.result {
        None => capture.result = Some(Ok(tactics.to_vec())),
        Some(Ok(existing)) if existing == tactics => {}
        Some(Ok(_)) => {
            capture.result = Some(Err(
                "selected tactic expands differently across proof obligations".to_string(),
            ));
        }
        Some(Err(_)) => {}
    }
}

/// Notes that the selected source tactic occurrence sits inside a checked
/// execution region the kernel proved infeasible, so the driver drops the
/// region without running it.
///
/// This is only a fallback answer. Verification continues, and an occurrence
/// that also runs on a feasible path records its real expansion into
/// `result`, which wins. Without the note, expansion could not tell a tactic
/// that legitimately performed no checked work on any retained path from a
/// capture the lowering lost, so it reported both as a missing source tactic
/// while `click verify` accepted the proof.
pub(super) fn note_dropped_path_tactic_occurrence(capture: Option<&mut ExpansionCapture>) {
    if let Some(capture) = capture {
        capture.dropped_path_occurrence = true;
    }
}

pub(super) fn capture_selects_source(
    capture: Option<&ExpansionCapture>,
    site: &ProofSite,
    source_index: usize,
) -> bool {
    capture.is_some_and(|capture| capture.selects(site, source_index))
}

pub(super) fn selected_tactic_index_for_site(
    capture: Option<&ExpansionCapture>,
    site: &ProofSite,
) -> Option<usize> {
    capture
        .filter(|capture| capture.site == *site)
        .and_then(|capture| capture.source_index)
}

pub(super) fn proof_site_for_claims(
    function_block: &FunctionBlock,
    claims: &[FunctionClaimRef<'_>],
    grouped_contract: bool,
) -> Option<ProofSite> {
    let claim = if grouped_contract {
        ContractProofClaim::Grouped
    } else {
        match claims {
            [FunctionClaimRef::Ensure(index, _)] => ContractProofClaim::Ensure(*index),
            [FunctionClaimRef::ExceptionalEnsure(index, _)] => {
                ContractProofClaim::ExceptionalEnsure(*index)
            }
            _ => return None,
        }
    };
    Some(ProofSite::FunctionClaim {
        function_name: function_block.signature().name().to_string(),
        claim,
    })
}

/// Marks the capture active when it matches this tactic. The tactic's
/// expansion itself comes from its builder scope; the capture only decides
/// which tactic's scoped result is the requested one.
pub(super) fn begin_tactic_expansion_capture(
    capture: Option<&mut ExpansionCapture>,
    source_index: usize,
    proof_site: Option<&ProofSite>,
) -> bool {
    let Some(capture) = capture else {
        return false;
    };
    if proof_site != Some(&capture.site) {
        return false;
    }
    let outer = capture;
    let Some(capture) = outer.target_mut(source_index) else {
        return false;
    };
    if capture.active
        || capture.source_index != Some(source_index)
        || proof_site != Some(&capture.site)
    {
        return false;
    }
    capture.active = true;
    if let Some(batch) = &mut outer.batch {
        batch.active_source = Some(source_index);
    }
    true
}

/// `allow_empty` accepts an empty expansion as the exact answer: the selected
/// tactic contributed no surface tactics to the accepted certificate, so the
/// rewrite removes it. Every other caller keeps the empty guard — for them an
/// empty capture means the lowering lost the tactics, not that none exist.
///
/// The first completed capture wins; verification continues normally either
/// way.
pub(super) fn finish_tactic_expansion_capture(
    capture: Option<&mut ExpansionCapture>,
    proof_certificate_builder: &ProofCertificateBuilder,
    allow_empty: bool,
) {
    let Some(capture) = capture else {
        return;
    };
    let Some(capture) = capture.active_target_mut() else {
        return;
    };
    if capture.result.is_some() {
        return;
    }
    capture.result = Some(match &proof_certificate_builder.blocker {
        Some(blocker) => Err(format!("could not expand selected tactic: {blocker}")),
        None if proof_certificate_builder.steps.is_empty() && !allow_empty => {
            Err("selected tactic produced no standalone surface expansion".to_string())
        }
        None => ProofCertificate::from_steps(proof_certificate_builder.steps.clone())
            .map(|certificate| certificate.to_proof_tactics())
            .map_err(|error| error.raw_summary().to_string()),
    });
}

pub(super) fn tactic_expansion_capture_is_active(capture: Option<&ExpansionCapture>) -> bool {
    capture.is_some_and(|capture| match &capture.batch {
        Some(batch) => batch
            .active_source
            .and_then(|index| batch.targets.get(&index))
            .is_some_and(|target| target.active),
        None => capture.active,
    })
}

pub(super) fn resume_deferred_tactic_expansion_capture(
    capture: Option<&mut ExpansionCapture>,
    cursor: &ExpansionCursor,
    proof_site: Option<&ProofSite>,
) -> Result<(), ClickError> {
    let Some(deferred) = &cursor.deferred_tactic_capture else {
        return Ok(());
    };
    let Some(capture) = capture else {
        return Err(ClickError::new(
            "selected-tactic expansion capture was lost before deferred finalization",
        ));
    };
    if proof_site != Some(&capture.site) || !capture.selects(&capture.site, deferred.source_index) {
        return Err(ClickError::new(
            "deferred tactic capture no longer matches the selected proof occurrence",
        ));
    }
    if let Some(batch) = &mut capture.batch {
        batch.active_source = Some(deferred.source_index);
    }
    if let Some(target) = capture.target_mut(deferred.source_index) {
        target.active = true;
    }
    Ok(())
}

#[derive(Clone, PartialEq)]
pub(super) struct SurfacePathChoice {
    pub(super) occurrence: usize,
    pub(super) selector: SurfacePathSelector,
    pub(super) value: bool,
    pub(super) tactic_offset: usize,
    pub(super) scope_end: Option<SurfaceScopeEnd>,
}

/// The checked lexical scope ends before the source continuation. Both offsets
/// refer to the same path, including cases nested inside this scope.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct SurfaceScopeEnd {
    pub(super) step_offset: usize,
    pub(super) nested_choices: usize,
    pub(super) keep_scope: bool,
    pub(super) exit: ScopeCompletion,
}

/// A refutation ends at the checked arm boundary. Only a private proof
/// owns the contract evidence after that boundary.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum ScopeCompletion {
    Rejoin,
    Private,
    Refuted,
}

type JoinedArmBody = (Vec<ProofStep>, Vec<SurfacePathChoice>);

/// Private exits have their own cursors. The checked group of all
/// other arms may have a shared tail, or may have proved false.
#[derive(PartialEq)]
pub(super) struct CheckedReturnJoin {
    pub(super) bodies: Vec<JoinedArmBody>,
    pub(super) exit: ScopeCompletion,
}

#[derive(Clone, PartialEq)]
pub(super) enum SurfacePathSelector {
    Joined(Arc<CheckedReturnJoin>),
    Proposition(SyntaxProposition),
    IfEnsuring(SyntaxProposition, Arc<[ProofAssertion]>),
    /// The arm of a `cases` split on this disjunction: `true` is its left
    /// side.
    Disjunction(SyntaxProposition, Option<Arc<[ProofAssertion]>>),
    CallOutcome,
    /// The arm of a constructor `match`, by its index in the written arms.
    /// The choice's `value` is unused.
    MatchArm(Arc<ProofMatch>, usize),
    /// A resource scope with one body on every outcome that reaches it.
    Open(Arc<OpenTarget>),
}

impl SurfacePathSelector {
    /// Whether two choices at one source occurrence are taken at the same
    /// split. The arms of one `match` are one split; the occurrence already
    /// names the `match`, so its tree is not compared.
    fn same_split(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::MatchArm(..), Self::MatchArm(..)) => true,
            _ => self == other,
        }
    }
}

impl ProofCertificateBuilder {
    pub(super) fn block(&mut self, message: impl Into<String>) {
        if self.blocker.is_none() {
            self.blocker = Some(message.into());
            self.steps.clear();
            self.path_choices.clear();
        }
    }
}

pub(super) fn record_post_execution_surface_tactic(
    path_tactics: &mut Vec<ProofTactic>,
    capture_tactics: &mut Vec<ProofTactic>,
    deferred_capture: Option<&DeferredTacticCapture>,
    post_execution_index: usize,
    tactic_index: usize,
    tactic: ProofTactic,
) {
    if deferred_capture.is_some_and(|capture| {
        capture.tactic_index == tactic_index
            && (capture.post_execution_index == post_execution_index
                || capture.post_execution_index == DeferredTacticCapture::NESTED)
    }) {
        capture_tactics.push(tactic.clone());
    }
    path_tactics.push(tactic);
}

fn selector_body(arm: &ProofCertificate) -> &[ProofStep] {
    arm.steps()
        .strip_prefix(&[ProofStep::Finish])
        .unwrap_or(arm.steps())
}

fn append_surface_step_to_certificate(proof: &mut ProofCertificate, step: &ProofStep) {
    if !proof.is_pruned_execution_arm() {
        append_surface_step_to_leaves_ref(proof.steps_mut(), step);
    }
}

/// A scope ending in an unjoined model match completes execution in its
/// lexical arms. Outcome suffixes must stay there so constructor bindings
/// cannot escape the resource block. An `ensuring` match instead rejoins
/// before scope close and leaves later operations outside the block.
pub(super) fn ends_in_terminal_match(mut steps: &[ProofStep]) -> bool {
    loop {
        match steps.last() {
            Some(ProofStep::Dispatch { finished, .. }) => return !finished.is_empty(),
            Some(ProofStep::Match { ensuring: None, .. })
            | Some(ProofStep::Match {
                continuation: Some(_),
                ..
            }) => return true,
            Some(ProofStep::Open { proof, .. }) => steps = proof.steps(),
            _ => return false,
        }
    }
}

/// Finish an exit-reaching open scope with its deferred operations and any
/// restoration proof. Operations after the close are appended separately.
fn attach_deferred_open_tail(
    steps: &mut Vec<ProofStep>,
    step: &ProofStep,
    frontier_prefix_len: Option<usize>,
) -> bool {
    let ProofStep::Open {
        resource,
        proof,
        deferred_tail: Some(tail),
    } = step
    else {
        return false;
    };
    // The operations checked before this close have already been appended.
    // Move them back into the scope where they were written.
    let is_open = |step: &ProofStep| {
        matches!(
            step,
            ProofStep::Open {
                deferred_tail: None,
                ..
            }
        )
    };
    // A newly synthesized outcome scope is already closed. Its siblings
    // can still contain the deferred close of a scope from the C frontier.
    let prefix_len = frontier_prefix_len.unwrap_or(steps.len()).min(steps.len());
    let Some(scope_index) = steps[..prefix_len].iter().rposition(is_open) else {
        return false;
    };
    let suffix = &steps[scope_index + 1..];
    let ProofStep::Open {
        resource: scope,
        proof: scope_body,
        ..
    } = &steps[scope_index]
    else {
        unreachable!("matched open scope")
    };
    let mut body = scope_body.steps().to_vec();
    if scope != resource {
        // A nested scope reached return before its enclosing scope closed.
        // Follow the enclosing certificate to the matching scope.
        let nested_prefix_len =
            frontier_prefix_len.map(|_| body.len() + prefix_len - scope_index - 1);
        body.extend(suffix.iter().cloned());
        if !attach_deferred_open_tail(&mut body, step, nested_prefix_len) {
            return false;
        }
    } else if let OpenTarget::Composite(resource @ ResourceClause::Named { .. }) = resource
        && ends_in_terminal_match(&body)
    {
        for step in suffix.iter().chain(proof.steps()) {
            append_surface_step_to_leaves_ref(&mut body, step);
        }
        if *tail == DeferredOpenTail::Restore {
            append_surface_step_to_leaves_ref(
                &mut body,
                &ProofStep::FoldResource(resource.clone()),
            );
        }
    } else {
        body.extend(suffix.iter().cloned());
        body.extend(proof.steps().iter().cloned());
    }
    let Ok(body) = ProofCertificate::from_steps(body) else {
        return false;
    };
    steps.truncate(scope_index + 1);
    let ProofStep::Open {
        proof: scope_body, ..
    } = &mut steps[scope_index]
    else {
        unreachable!("matched open scope")
    };
    **scope_body = body;
    true
}

pub(super) fn append_surface_step_to_leaves(steps: &mut Vec<ProofStep>, step: ProofStep) {
    append_surface_step_to_leaves_ref(steps, &step);
}

// Borrow the common step through the traversal. Its large owned enum and
// clone temporaries belong only at leaves, not in every recursive frame.
#[inline(never)]
fn push_surface_step(steps: &mut Vec<ProofStep>, step: &ProofStep) {
    // Nested terminal matches can route several private suffixes to the
    // same leaf. Only the first marker switches that leaf to its contract.
    if matches!(step, ProofStep::Finish) && matches!(steps.last(), Some(ProofStep::Finish)) {
        return;
    }
    steps.push(step.clone());
}

/// Append one arm's suffix in its written order. Its first steps can belong
/// to the leaves of a split the arm already ends in. Once a step stands in
/// the arm itself, the rest follow it, also when that step is a split.
#[inline(never)]
fn append_surface_suffix_to_certificate(proof: &mut ProofCertificate, suffix: &[ProofStep]) {
    if proof.is_pruned_execution_arm() {
        return;
    }
    let steps = proof.steps_mut();
    let mut frontier_len = steps.len();
    for step in suffix {
        if steps.last().is_some_and(ProofStep::ends_refuted_path) {
            return;
        }
        if attach_deferred_open_tail(steps, step, Some(frontier_len)) {
            frontier_len = steps.len();
        } else if steps.len() == frontier_len {
            append_surface_step_to_leaves_ref(steps, step);
        } else {
            push_surface_step(steps, step);
        }
    }
}

#[inline(never)]
fn append_surface_step_to_leaves_ref(steps: &mut Vec<ProofStep>, step: &ProofStep) {
    #[cfg(test)]
    SURFACE_LEAF_VISITS.with(|visits| visits.set(visits.get() + 1));
    if steps.last().is_some_and(ProofStep::ends_refuted_path) {
        return;
    }
    if let Some(ProofStep::Dispatch { arms, finished, .. }) = steps.last_mut()
        && !finished.is_empty()
    {
        for &index in finished.iter() {
            append_surface_step_to_certificate(&mut arms[index], step);
        }
        return;
    }
    if let Some(ProofStep::Match {
        arms,
        continuation: Some(continuation),
        ..
    }) = steps.last_mut()
    {
        for arm in arms {
            if arm.leaves_join {
                append_surface_step_to_certificate(&mut arm.proof, step);
            }
        }
        append_surface_step_to_certificate(continuation, step);
        return;
    }
    if attach_deferred_open_tail(steps, step, None) {
        return;
    }
    if let Some(ProofStep::Open { proof, .. }) = steps.last_mut()
        && ends_in_terminal_match(proof.steps())
    {
        append_surface_step_to_certificate(proof, step);
        return;
    }
    if let Some(ProofStep::Match {
        scrutinee,
        ensuring: None,
        arms,
        continuation: None,
    }) = steps.last_mut()
    {
        // The terminal join retains a path selector for deferred operations.
        // Serialize those operations inside the original lexical constructor
        // arms, not after the match where field names escape.
        let selected = (0..arms.len())
            .map(|index| match_arm_suffix(step, scrutinee, arms, index))
            .collect::<Option<Vec<_>>>();
        match selected {
            Some(per_arm) => {
                for (arm, suffix) in arms.iter_mut().zip(per_arm) {
                    for next in &suffix {
                        append_surface_step_to_certificate(&mut arm.proof, next);
                    }
                }
            }
            None => {
                for arm in arms {
                    append_surface_step_to_certificate(&mut arm.proof, step);
                }
            }
        }
        return;
    }
    if let Some(ProofStep::If {
        condition: existing_condition,
        ensuring: None,
        then_proof,
        else_proof,
        ..
    }) = steps.last_mut()
    {
        if let ProofStep::If {
            condition,
            then_proof: selected_then,
            else_proof: selected_else,
            ..
        } = step
            && condition == existing_condition
        {
            // The selector's private exit belongs to the generated split.
            // The execution arm already reached its own exit and retains
            // any explicitly written finish at its original position.
            for (arm, selected) in [(then_proof, selected_then), (else_proof, selected_else)] {
                append_surface_suffix_to_certificate(arm, selector_body(selected));
            }
            return;
        }
        append_surface_step_to_certificate(then_proof, step);
        append_surface_step_to_certificate(else_proof, step);
    } else if let Some(ProofStep::Cases {
        disjunction,
        ensuring: None,
        left_proof,
        right_proof,
    }) = steps.last_mut()
    {
        if let ProofStep::Cases {
            disjunction: selected,
            ensuring: None,
            left_proof: selected_left,
            right_proof: selected_right,
        } = step
            && selected == disjunction
        {
            append_surface_suffix_to_certificate(left_proof, selector_body(selected_left));
            append_surface_suffix_to_certificate(right_proof, selector_body(selected_right));
            return;
        }
        append_surface_step_to_certificate(left_proof, step);
        append_surface_step_to_certificate(right_proof, step);
    } else if let Some(ProofStep::CallOutcomes {
        returned_proof,
        threw_proof,
        ..
    }) = steps.last_mut()
    {
        if let ProofStep::CallOutcomes {
            returned_proof: selected_returned,
            threw_proof: selected_threw,
            ..
        } = step
        {
            for next in selected_returned.steps() {
                append_surface_step_to_certificate(returned_proof, next);
            }
            for next in selected_threw.steps() {
                append_surface_step_to_certificate(threw_proof, next);
            }
            return;
        }
        append_surface_step_to_certificate(returned_proof, step);
        append_surface_step_to_certificate(threw_proof, step);
    } else {
        push_surface_step(steps, step);
    }
}

/// Resolves a deferred step against one constructor arm of an enclosing
/// `match`.
///
/// A match of any width is joined by a chain of two-way group splits, so a
/// deferred operation arrives as a nested `if` tree whose conditions select
/// constructor subsets. Following the chain down to `index` gives that arm
/// exactly the operations its own path ran. `None` means the step is an
/// ordinary surface `if` that belongs in every arm; cloning the whole tree
/// into every arm instead would re-emit the complete N-leaf join tree N times,
/// making the certificate quadratic in the constructor count.
fn match_arm_suffix(
    step: &ProofStep,
    scrutinee: &SyntaxTerm,
    arms: &[CertificateInductionArm],
    index: usize,
) -> Option<Vec<ProofStep>> {
    let ProofStep::If {
        condition,
        then_proof,
        else_proof,
        ..
    } = step
    else {
        return None;
    };
    let selection = match_arm_selection(condition, scrutinee, arms)?;
    let side = if *selection.get(index)? {
        then_proof
    } else {
        else_proof
    };
    let mut suffix = Vec::with_capacity(side.steps().len());
    // The generated selector owns its finish marker. When the enclosing
    // constructor already selects this path, only its body belongs here.
    for next in selector_body(side) {
        match match_arm_suffix(next, scrutinee, arms, index) {
            Some(nested) => suffix.extend(nested),
            None => suffix.push(next.clone()),
        }
    }
    Some(suffix)
}

/// Reads a group-split condition as the constructor subset it selects.
///
/// The condition a match group split writes is a match over the same
/// scrutinee, arm for arm, whose body is `1` on the selected constructors and
/// `0` on the rest, compared against `1`. `Some(selection)` holds one flag per
/// constructor arm, in arm order; `None` means the condition is an ordinary
/// surface `if` that belongs in every arm.
///
/// A group split always separates the constructors into two non-empty sides,
/// so a condition that selects all of them or none of them is not one, and
/// keeping both sides for it preserves the earlier two-constructor rule.
fn match_arm_selection(
    condition: &SyntaxProposition,
    scrutinee: &SyntaxTerm,
    arms: &[CertificateInductionArm],
) -> Option<Vec<bool>> {
    let SyntaxProposition::Comparison {
        left:
            SyntaxTerm::AlgebraicMatch {
                scrutinee: selected,
                arms: selector_arms,
            },
        operator: ComparisonOperator::Equal,
        right,
    } = condition
    else {
        return None;
    };
    if !matches!(
        right
            .machine_word(MachineIntegerType::Int32)
            .and_then(|word| word.written_literal_bits()),
        Some((MachineIntegerType::Int32, 1))
    ) || arms.len() != selector_arms.len()
        || selected.as_ref() != scrutinee
    {
        return None;
    }
    let selection = arms
        .iter()
        .zip(selector_arms)
        .map(|(arm, selector)| {
            let (MachineIntegerType::Int32, bits) = selector
                .body
                .machine_word(MachineIntegerType::Int32)?
                .written_literal_bits()?
            else {
                return None;
            };
            (arm.type_name == selector.type_name
                && arm.variant == selector.variant
                && arm.bindings == selector.bindings
                && constant_u32(bits) <= 1)
                .then_some(constant_u32(bits) == 1)
        })
        .collect::<Option<Vec<_>>>()?;
    (selection.iter().any(|selected| *selected) && selection.iter().any(|selected| !selected))
        .then_some(selection)
}

pub(super) fn append_surface_tactics_by_leaf(
    steps: &mut Vec<ProofStep>,
    path_tactics: &[Vec<ProofTactic>],
    call_edges: Option<&[bool]>,
) -> Result<(), String> {
    let path_steps = path_tactics
        .iter()
        .map(|tactics| {
            ProofCertificate::from_proof_tactics(tactics)
                .map(ProofCertificate::into_steps)
                .map_err(|error| format!("path contained a non-simple tactic: {error}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    append_surface_steps_by_leaf(steps, &path_steps, call_edges)
}

pub(super) fn append_surface_steps_by_leaf(
    steps: &mut Vec<ProofStep>,
    path_steps: &[Vec<ProofStep>],
    call_edges: Option<&[bool]>,
) -> Result<(), String> {
    if let Some(common) = path_steps.first()
        && path_steps.iter().all(|path| path == common)
    {
        for step in common {
            append_surface_step_to_leaves(steps, step.clone());
        }
        return Ok(());
    }
    if let Some([first, second]) = call_edges
        && first != second
        && path_steps.len() == 2
    {
        let returned_steps = &path_steps[usize::from(!*first)];
        let threw_steps = &path_steps[usize::from(*first)];
        if let Some(ProofStep::CallOutcomes {
            returned_proof,
            threw_proof,
            ..
        }) = steps.last_mut()
        {
            returned_proof
                .steps_mut()
                .extend(returned_steps.iter().cloned());
            threw_proof.steps_mut().extend(threw_steps.iter().cloned());
            return Ok(());
        }
    }

    append_execution_paths(steps, path_steps, false)
}

pub(super) fn append_execution_paths(
    steps: &mut Vec<ProofStep>,
    path_steps: &[Vec<ProofStep>],
    private_arms: bool,
) -> Result<(), String> {
    append_execution_paths_in_scope(steps, path_steps, private_arms, None)
}

/// A private path may have left one or more scopes opened outside its
/// certificate. Each restoration belongs to that path's lexical scope.
pub(super) struct EnclosingOpen<'a> {
    pub(super) resource: &'a OpenTarget,
    pub(super) parent: Option<&'a Self>,
}

/// The open leaves of `steps`: how many suffixes
/// [`append_execution_paths_in_scope`] places there when each takes one.
/// `arms` holds the same for the arms of a last step that splits the proof or
/// opens a scope, and is empty for any other last step.
struct OpenLeaves<'s> {
    steps: &'s [ProofStep],
    count: usize,
    arms: Vec<OpenArm<'s>>,
}

struct OpenArm<'s> {
    /// The arm's position among the written arms.
    index: usize,
    leaves: OpenLeaves<'s>,
}

impl<'s> OpenLeaves<'s> {
    fn of(steps: &'s [ProofStep]) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let leaf = |count| Self {
            steps,
            count,
            arms: Vec::new(),
        };
        let split = |arms: Vec<OpenArm<'s>>| Self {
            steps,
            count: arms.iter().map(|arm| arm.leaves.count).sum(),
            arms,
        };
        let two = |first, second| split(vec![OpenArm::of(0, first), OpenArm::of(1, second)]);
        let Some(last) = steps.last() else {
            return leaf(1);
        };
        if last.ends_refuted_path() {
            return leaf(0);
        }
        match last {
            ProofStep::Dispatch { arms, finished, .. } if !finished.is_empty() => split(
                finished
                    .iter()
                    .map(|&index| OpenArm::of(index, &arms[index]))
                    .collect(),
            ),
            ProofStep::Match {
                arms,
                continuation: Some(continuation),
                ..
            } => leaf(
                arms.iter()
                    .filter(|arm| arm.leaves_join)
                    .map(|arm| &*arm.proof)
                    .chain([&**continuation])
                    .map(|proof| OpenArm::of(0, proof).leaves.count)
                    .sum(),
            ),
            ProofStep::Match {
                ensuring: None,
                arms,
                ..
            } => split(
                arms.iter()
                    .enumerate()
                    .filter(|(_, arm)| !arm.proof.is_pruned_execution_arm())
                    .map(|(index, arm)| OpenArm::of(index, &arm.proof))
                    .collect(),
            ),
            ProofStep::Open {
                proof,
                deferred_tail,
                ..
            } if ends_in_terminal_match(proof.steps())
                || deferred_tail.is_none()
                    && matches!(
                        proof.steps().last(),
                        Some(
                            ProofStep::If { .. }
                                | ProofStep::Cases { .. }
                                | ProofStep::CallOutcomes { .. }
                                | ProofStep::Open { .. }
                        )
                    ) =>
            {
                split(vec![OpenArm::of(0, proof)])
            }
            ProofStep::If {
                then_proof: first,
                else_proof: second,
                ..
            }
            | ProofStep::Cases {
                ensuring: None,
                left_proof: first,
                right_proof: second,
                ..
            } => two(first, second),
            ProofStep::Branch {
                then_proof: first,
                else_proof: second,
                ..
            }
            | ProofStep::CallOutcomes {
                returned_proof: first,
                threw_proof: second,
                ..
            } => leaf(two(first, second).count),
            _ => leaf(1),
        }
    }
}

impl<'s> OpenArm<'s> {
    fn of(index: usize, proof: &'s ProofCertificate) -> Self {
        let leaves = if proof.is_pruned_execution_arm() {
            OpenLeaves {
                steps: &[],
                count: 0,
                arms: Vec::new(),
            }
        } else {
            OpenLeaves::of(proof.steps())
        };
        Self { index, leaves }
    }
}

/// The exits of one finished arm, in leaf order, grouped by the leaf of
/// `steps` each reached. One exit per open leaf is placed by that order: a
/// split whose arms have no tactic after their `return` records no choice.
/// Otherwise a proof case after a `return` split some leaf's outcome, and
/// each exit's leading choices select its arms. The choices left at the leaf
/// are that outcome's own cases.
pub(super) fn group_exits_by_surface_leaf<'p>(
    steps: &[ProofStep],
    exits: Vec<SurfaceAlternative<'p>>,
) -> Result<Vec<Vec<SurfaceAlternative<'p>>>, String> {
    fn at_leaves<'p>(
        open: &OpenLeaves<'_>,
        exits: Vec<SurfaceAlternative<'p>>,
        groups: &mut Vec<Vec<SurfaceAlternative<'p>>>,
    ) -> Result<(), String> {
        match open.steps.last() {
            Some(split) if !open.arms.is_empty() => in_arms(split, &open.arms, exits, groups),
            _ => {
                groups.push(exits);
                Ok(())
            }
        }
    }

    fn in_arms<'p>(
        split: &ProofStep,
        arms: &[OpenArm<'_>],
        exits: Vec<SurfaceAlternative<'p>>,
        groups: &mut Vec<Vec<SurfaceAlternative<'p>>>,
    ) -> Result<(), String> {
        crate::instrumentation::record_deterministic_work(arms.len() + exits.len());
        if exits.len() == arms.iter().map(|arm| arm.leaves.count).sum::<usize>() {
            groups.extend(exits.into_iter().map(|exit| vec![exit]));
            return Ok(());
        }
        if let [arm] = arms {
            return at_leaves(&arm.leaves, exits, groups);
        }
        // A split of several arms is checked as nested splits, each of which
        // separates the first half of the arms still possible.
        let (first, second) = arms.split_at(arms.len() / 2);
        const OTHER_SPLIT: &str =
            "a finished arm's exit took a different split from the written one";
        // The condition is as long as the split, so one exit answers for all.
        let made_at = exits
            .first()
            .and_then(|exit| exit.choices.first())
            .filter(|choice| choice.separates(split, first))
            .ok_or(OTHER_SPLIT)?
            .occurrence;
        let (mut left, mut right) = (Vec::new(), Vec::new());
        for mut exit in exits {
            let (choice, rest) = exit
                .choices
                .split_first()
                .filter(|(choice, _)| choice.occurrence == made_at)
                .ok_or(OTHER_SPLIT)?;
            exit.choices = rest;
            if choice.value {
                left.push(exit);
            } else {
                right.push(exit);
            }
        }
        for (arms, exits) in [(first, left), (second, right)] {
            in_arms(split, arms, exits, groups)?;
        }
        Ok(())
    }

    let mut groups = Vec::new();
    at_leaves(&OpenLeaves::of(steps), exits, &mut groups)?;
    Ok(groups)
}

impl SurfacePathChoice {
    /// Whether this choice was made at the written `split`, with `true` for
    /// the arms in `first`.
    fn separates(&self, split: &ProofStep, first: &[OpenArm<'_>]) -> bool {
        use super::proof_object::same_branch_condition;
        match (&self.selector, split) {
            (SurfacePathSelector::Proposition(taken), ProofStep::If { condition, .. }) => {
                same_branch_condition(taken, condition)
            }
            (SurfacePathSelector::Disjunction(taken, _), ProofStep::Cases { disjunction, .. }) => {
                same_branch_condition(taken, disjunction)
            }
            (SurfacePathSelector::Proposition(taken), ProofStep::Match { arms, .. }) => {
                super::proof_object::match_arm_group(taken, arms.len()).is_some_and(|selected| {
                    selected.iter().filter(|&&selected| selected).count() == first.len()
                        && first.iter().all(|arm| selected[arm.index])
                })
            }
            // The position of the split among the dispatched arms identifies
            // it: a `switch` keeps its labels rather than their conditions.
            (SurfacePathSelector::Proposition(_), ProofStep::Dispatch { .. }) => true,
            _ => false,
        }
    }
}

pub(super) fn append_execution_paths_in_scope(
    steps: &mut Vec<ProofStep>,
    path_steps: &[Vec<ProofStep>],
    private_arms: bool,
    scope: Option<&EnclosingOpen<'_>>,
) -> Result<(), String> {
    struct Cursor {
        next: usize,
        private_arms: bool,
    }

    fn append_certificate(
        proof: &mut ProofCertificate,
        path_steps: &[Vec<ProofStep>],
        next_path: &mut Cursor,
        open_scope: Option<&EnclosingOpen<'_>>,
    ) {
        if !proof.is_pruned_execution_arm() {
            append(proof.steps_mut(), path_steps, next_path, open_scope);
        }
    }

    pub(super) fn append(
        steps: &mut Vec<ProofStep>,
        path_steps: &[Vec<ProofStep>],
        next_path: &mut Cursor,
        open_scope: Option<&EnclosingOpen<'_>>,
    ) {
        #[cfg(test)]
        SURFACE_LEAF_VISITS.with(|visits| visits.set(visits.get() + 1));
        if steps.last().is_some_and(ProofStep::ends_refuted_path) {
            return;
        }
        if let Some(ProofStep::Dispatch { arms, finished, .. }) = steps.last_mut()
            && !finished.is_empty()
        {
            for &index in finished.iter() {
                append_certificate(&mut arms[index], path_steps, next_path, open_scope);
            }
            return;
        }
        if let Some(ProofStep::Match {
            arms,
            continuation: Some(continuation),
            ..
        }) = steps.last_mut()
        {
            // Checked execution publishes the finishing constructors first,
            // followed by the paths of the single continuing group.
            for arm in arms {
                if arm.leaves_join {
                    append_certificate(&mut arm.proof, path_steps, next_path, open_scope);
                }
            }
            append_certificate(continuation, path_steps, next_path, open_scope);
            return;
        }
        if let Some(ProofStep::Open {
            resource,
            proof,
            deferred_tail: None,
        }) = steps.last_mut()
            && matches!(
                proof.steps().last(),
                Some(
                    ProofStep::If { .. }
                        | ProofStep::Cases { .. }
                        | ProofStep::CallOutcomes { .. }
                        | ProofStep::Open { .. }
                )
            )
            // The first arm may already have folded this resource.
            // Private arms still own their respective contract proofs.
            && (next_path.private_arms || path_steps.get(next_path.next).is_some_and(|suffix| {
                suffix.iter().any(|step| {
                    matches!(step, ProofStep::Open {
                    resource: closing, deferred_tail: Some(_), ..
                } if closing == resource)
                })
            }))
        {
            // A scope shared by several return paths needs each path's
            // restoration proof in its own arm, before its closing fold.
            let scope = EnclosingOpen {
                resource,
                parent: open_scope,
            };
            append_certificate(proof, path_steps, next_path, Some(&scope));
            return;
        }
        if let Some(ProofStep::Open {
            resource, proof, ..
        }) = steps.last_mut()
            && ends_in_terminal_match(proof.steps())
        {
            let scope = EnclosingOpen {
                resource,
                parent: open_scope,
            };
            append_certificate(proof, path_steps, next_path, Some(&scope));
            return;
        }
        if let Some(ProofStep::Match {
            ensuring: None,
            arms,
            ..
        }) = steps.last_mut()
        {
            for arm in arms {
                append_certificate(&mut arm.proof, path_steps, next_path, open_scope);
            }
            return;
        }
        if let Some(
            ProofStep::If {
                then_proof,
                else_proof,
                ..
            }
            | ProofStep::Branch {
                then_proof,
                else_proof,
                ..
            },
        ) = steps.last_mut()
        {
            append_certificate(then_proof, path_steps, next_path, open_scope);
            append_certificate(else_proof, path_steps, next_path, open_scope);
        } else if let Some(ProofStep::Cases {
            ensuring: None,
            left_proof,
            right_proof,
            ..
        }) = steps.last_mut()
        {
            append_certificate(left_proof, path_steps, next_path, open_scope);
            append_certificate(right_proof, path_steps, next_path, open_scope);
        } else if let Some(ProofStep::CallOutcomes {
            returned_proof,
            threw_proof,
            ..
        }) = steps.last_mut()
        {
            // A call fork joins its returned arm's paths before its threw
            // arm's, as a C `if` joins then before else.
            append_certificate(returned_proof, path_steps, next_path, open_scope);
            append_certificate(threw_proof, path_steps, next_path, open_scope);
        } else if let Some(suffix) = path_steps.get(next_path.next) {
            let mut pending = open_scope;
            for step in suffix {
                // A path that already folded an inner instance may only
                // have deferred operations for the remaining outer ones.
                let mut closing = None;
                if let ProofStep::Open {
                    resource,
                    deferred_tail: Some(_),
                    ..
                } = step
                {
                    let mut cursor = pending;
                    while let Some(scope) = cursor {
                        if scope.resource == resource {
                            closing = Some(scope.resource);
                            pending = scope.parent;
                            break;
                        }
                        cursor = scope.parent;
                    }
                }
                append_scoped_leaf_step(steps, step, closing);
            }
            next_path.next += 1;
        }
    }

    let mut cursor = Cursor {
        next: 0,
        private_arms,
    };
    append(steps, path_steps, &mut cursor, scope);
    let next_path = cursor.next;
    if next_path == path_steps.len() {
        Ok(())
    } else {
        Err(format!(
            "surface/certificate path coverage diverged at p{next_path}: surface has {next_path} paths but frame certificate has {}",
            path_steps.len()
        ))
    }
}

fn append_scoped_leaf_step(
    steps: &mut Vec<ProofStep>,
    step: &ProofStep,
    open_scope: Option<&OpenTarget>,
) {
    if attach_deferred_open_tail(steps, step, None) {
        return;
    }
    if let ProofStep::Open {
        resource,
        proof,
        deferred_tail: Some(tail),
    } = step
        && open_scope == Some(resource)
    {
        steps.extend(proof.steps().iter().cloned());
        if *tail == DeferredOpenTail::Restore
            && let OpenTarget::Composite(resource @ ResourceClause::Named { .. }) = resource
        {
            steps.push(ProofStep::FoldResource(resource.clone()));
        }
    } else {
        push_surface_step(steps, step);
    }
}

/// The steps a branch path continues through when a certificate ends in a
/// proof `match` with exactly one arm, such as a match on a single-variant
/// model field: every path takes that arm, so it selects nothing and the
/// path's later surface `if`s sit inside it. A match with several arms is a
/// decision of its own and stops the walk.
pub(super) fn through_single_arm_matches(mut steps: &[ProofStep]) -> &[ProofStep] {
    while let Some(ProofStep::Match {
        ensuring: None,
        arms,
        ..
    }) = steps.last()
        && let [arm] = arms.as_slice()
    {
        steps = arm.proof.steps();
    }
    steps
}

/// [`through_single_arm_matches`] for a certificate being extended.
pub(super) fn through_single_arm_matches_mut(
    mut steps: &mut Vec<ProofStep>,
) -> &mut Vec<ProofStep> {
    while matches!(steps.last(), Some(ProofStep::Match { ensuring: None, arms, .. }) if arms.len() == 1)
    {
        let Some(ProofStep::Match { arms, .. }) = steps.last_mut() else {
            unreachable!()
        };
        steps = arms[0].proof.steps_mut();
    }
    steps
}

/// Appends a suffix at the one leaf of a surface certificate selected by
/// `branch_path`, following terminal proof cases and call outcomes outermost
/// first. The leaf takes the suffix the way [`append_surface_step_to_leaves`] would.
pub(super) fn append_surface_steps_at_step_branch_path(
    steps: &mut Vec<ProofStep>,
    branch_path: &[bool],
    suffix: Vec<ProofStep>,
    keep_scopes: bool,
) -> Result<(), String> {
    let mut current = through_single_arm_matches_mut(steps);
    let mut open_scope = None;
    for selected in branch_path {
        if matches!(current.last(), Some(ProofStep::Open { proof, deferred_tail: None, .. })
            if matches!(proof.steps().last(), Some(ProofStep::CallOutcomes { .. })))
        {
            let Some(ProofStep::Open {
                resource, proof, ..
            }) = current.last_mut()
            else {
                unreachable!("matched a scope with a terminal call split");
            };
            open_scope = Some(resource.clone());
            current = proof.steps_mut();
        }
        let (first, second) = match current.last_mut() {
            Some(ProofStep::If {
                then_proof,
                else_proof,
                ..
            })
            | Some(ProofStep::Branch {
                then_proof,
                else_proof,
                ..
            }) => (then_proof, else_proof),
            Some(ProofStep::Cases {
                ensuring: None,
                left_proof,
                right_proof,
                ..
            }) => (left_proof, right_proof),
            Some(ProofStep::CallOutcomes {
                returned_proof,
                threw_proof,
                ..
            }) => (returned_proof, threw_proof),
            _ => {
                return Err(
                    "execution path selects more surface branches than the certificate has"
                        .to_string(),
                );
            }
        };
        let arm = if *selected { first } else { second };
        current = through_single_arm_matches_mut(arm.steps_mut());
    }
    if matches!(
        current.last(),
        Some(
            ProofStep::If { .. }
                | ProofStep::Branch { .. }
                | ProofStep::Cases { ensuring: None, .. }
                | ProofStep::CallOutcomes { .. }
        )
    ) {
        return Err("execution path stops before its surface branch leaf".to_string());
    }
    if let Some(resource) = open_scope.as_ref() {
        for step in &suffix {
            append_scoped_leaf_step(current, step, Some(resource));
        }
    } else if keep_scopes {
        append_surface_steps_in_order(current, suffix);
    } else {
        for step in suffix {
            append_surface_step_to_leaves(current, step);
        }
    }
    Ok(())
}

/// Append a checked suffix whose steps already carry their lexical scopes.
/// Route into a terminal frontier split only before appending the suffix;
/// a scope synthesized from checked outcome steps already has its exact end.
pub(super) fn append_surface_steps_in_order(steps: &mut Vec<ProofStep>, suffix: Vec<ProofStep>) {
    let mut frontier_prefix_len = steps.len();
    // Only a split on the execution frontier can own the suffix. Closing
    // a deferred `with` can put a joined outcome match at the end of the
    // body. That match has already consumed its own arm certificates.
    let route_to_leaves = ends_in_terminal_match(steps)
        || matches!(
            steps.last(),
            Some(ProofStep::If { ensuring: None, .. } | ProofStep::Cases { ensuring: None, .. })
        );
    for step in suffix {
        if attach_deferred_open_tail(steps, &step, Some(frontier_prefix_len)) {
            frontier_prefix_len = steps.len();
        } else if steps.len() == frontier_prefix_len && route_to_leaves {
            append_surface_step_to_leaves_ref(steps, &step);
        } else {
            steps.push(step);
        }
    }
}

/// Appends one context's post-execution surface tactics as a flat top-level
/// suffix. A proof-branch context records its branch decision as a
/// [`SurfacePathChoice`]; the tactics it runs after that decision belong after
/// the branch choice — where cross-context synthesis will place the surface
/// `if` — not inside the leaves of an earlier execution branch, which would
/// graft one case's closers onto execution paths the case excluded.
pub(super) fn append_surface_steps_flat(steps: &mut Vec<ProofStep>, suffix: Vec<ProofStep>) {
    // A proof `match` is a branch choice whose arms bind names. The tactics
    // that follow it were written inside an arm and may read those names, so
    // they go back inside the arms the match left open, not after it.
    if ends_in_terminal_match(steps) {
        for step in suffix {
            append_surface_step_to_leaves(steps, step);
        }
    } else {
        append_surface_steps_in_order(steps, suffix);
    }
}

/// Appends a path-independent suffix at every leaf of a surface tactic tree.
/// An empty leaf takes the suffix; a leaf that already carries different
/// tactics is a stitching conflict.
pub(super) fn append_surface_tactics_at_every_leaf(
    tactics: &mut Vec<ProofTactic>,
    suffix: &[ProofTactic],
) -> Result<(), String> {
    if let Some(ProofTactic::If(proof_if)) = tactics.last_mut() {
        append_surface_tactics_at_every_leaf(&mut proof_if.then_tactics, suffix)?;
        append_surface_tactics_at_every_leaf(&mut proof_if.else_tactics, suffix)?;
        return Ok(());
    }
    if let Some(ProofTactic::CallOutcomes(outcomes)) = tactics.last_mut() {
        append_surface_tactics_at_every_leaf(&mut outcomes.returned_tactics, suffix)?;
        append_surface_tactics_at_every_leaf(&mut outcomes.threw_tactics, suffix)?;
        return Ok(());
    }
    if tactics.is_empty() {
        tactics.extend(suffix.iter().cloned());
        Ok(())
    } else if tactics == suffix {
        Ok(())
    } else {
        Err(
            "a path-independent tactic expansion conflicts with a leaf's existing expansion"
                .to_string(),
        )
    }
}

pub(super) fn append_surface_tactics_at_branch_path(
    tactics: &mut Vec<ProofTactic>,
    branch_path: &[bool],
    suffix: &[ProofTactic],
) -> Result<(), String> {
    pub(super) fn append(
        tactics: &mut Vec<ProofTactic>,
        branch_path: &[bool],
        next_branch: usize,
        suffix: &[ProofTactic],
    ) -> Result<(), String> {
        if let Some(ProofTactic::If(proof_if)) = tactics.last_mut() {
            let selected_then = *branch_path.get(next_branch).ok_or_else(|| {
                "surface branch skeleton has more branches than its execution path".to_string()
            })?;
            return append(
                if selected_then {
                    &mut proof_if.then_tactics
                } else {
                    &mut proof_if.else_tactics
                },
                branch_path,
                next_branch + 1,
                suffix,
            );
        }
        if let Some(ProofTactic::CallOutcomes(outcomes)) = tactics.last_mut() {
            let returned = *branch_path.get(next_branch).ok_or_else(|| {
                "surface call skeleton has more branches than its execution path".to_string()
            })?;
            return append(
                if returned {
                    &mut outcomes.returned_tactics
                } else {
                    &mut outcomes.threw_tactics
                },
                branch_path,
                next_branch + 1,
                suffix,
            );
        }
        if next_branch != branch_path.len() {
            return Err(format!(
                "execution path has {} branches but the surface skeleton has {next_branch}",
                branch_path.len()
            ));
        }
        if tactics.is_empty() {
            tactics.extend(suffix.iter().cloned());
        } else if tactics != suffix {
            return Err(
                "two execution paths require different tactic expansions at one surface leaf"
                    .to_string(),
            );
        }
        Ok(())
    }

    append(tactics, branch_path, 0, suffix)
}

/// Keeps the outermost surface case split of an already-admitted certificate,
/// recursively. Every retained step came from an admitted certificate.
pub(super) fn surface_branch_skeleton(steps: &[ProofStep]) -> Vec<ProofStep> {
    let Some(branch) = steps
        .iter()
        .rev()
        .find(|step| matches!(step, ProofStep::If { .. } | ProofStep::CallOutcomes { .. }))
    else {
        return Vec::new();
    };
    let arm = |proof: &ProofCertificate| {
        Box::new(ProofCertificate::from_validated_steps(
            surface_branch_skeleton(proof.steps()),
        ))
    };
    vec![match branch {
        ProofStep::If {
            condition,
            ensuring,
            then_proof,
            else_proof,
        } => ProofStep::If {
            condition: condition.clone(),
            ensuring: ensuring.clone(),
            then_proof: arm(then_proof),
            else_proof: arm(else_proof),
        },
        ProofStep::CallOutcomes {
            ensuring,
            payload_bindings,
            returned_proof,
            threw_proof,
        } => ProofStep::CallOutcomes {
            ensuring: ensuring.clone(),
            payload_bindings: payload_bindings.clone(),
            returned_proof: arm(returned_proof),
            threw_proof: arm(threw_proof),
        },
        _ => unreachable!(),
    }]
}

/// Repeated guards need their original execution points: their states
/// can denote different iterations by the time execution has returned.
pub(super) fn surface_has_repeated_branch_conditions(steps: &[ProofStep]) -> bool {
    let mut pending = vec![steps];
    let mut conditions = std::collections::HashSet::new();
    while let Some(steps) = pending.pop() {
        for step in steps {
            match step {
                ProofStep::If {
                    condition,
                    then_proof,
                    else_proof,
                    ..
                } => {
                    if !conditions.insert(condition) {
                        return true;
                    }
                    pending.push(then_proof.steps());
                    pending.push(else_proof.steps());
                }
                ProofStep::CallOutcomes {
                    returned_proof,
                    threw_proof,
                    ..
                } => {
                    pending.push(returned_proof.steps());
                    pending.push(threw_proof.steps());
                }
                ProofStep::Match {
                    arms, continuation, ..
                } => {
                    pending.extend(arms.iter().map(|arm| arm.proof.steps()));
                    if let Some(proof) = continuation {
                        pending.push(proof.steps());
                    }
                }
                _ => {}
            }
        }
    }
    false
}

pub(super) struct SurfaceAlternative<'a> {
    pub(super) steps: Vec<ProofStep>,
    pub(super) choices: &'a [SurfacePathChoice],
    pub(super) terminal_choices: Option<&'a Result<Vec<SurfacePathChoice>, String>>,
    pub(super) boolean_return: Option<bool>,
}

pub(super) fn synthesize_surface_alternatives_with_returns(
    paths: Vec<SurfaceAlternative<'_>>,
) -> Result<Vec<ProofStep>, String> {
    if paths.is_empty() {
        return Err("certified alternatives contained no paths".to_string());
    }
    let steps = synthesize_surface_cursors(
        paths
            .iter()
            .map(|path| SurfacePathCursor {
                steps: &path.steps,
                choices: path.choices,
                terminal_choices: path.terminal_choices,
                step: 0,
                choice: 0,
                inside_finishing_arm: false,
                boolean_return: path.boolean_return,
            })
            .collect(),
    )?;
    // The nested levels skipped this check; one walk of the finished tree
    // covers them all.
    if steps
        .iter()
        .any(crate::surface::proof_certificate::proof_step_contains_arithmetic_using)
    {
        return Err(
            "generated proof certificate retained source-only `ArithmeticUsing`; expand the smart request before serialization"
                .to_string(),
        );
    }
    Ok(steps)
}

/// One path's steps and branch choices from the split being synthesized
/// on. A choice's `tactic_offset` counts from the start of its path, so
/// descending past a split moves the cursor instead of removing the shared
/// prefix and renumbering every later choice: a run of `N` splits reads
/// each path's steps and choices once rather than once per split.
#[derive(Clone, Copy)]
struct SurfacePathCursor<'p> {
    steps: &'p [ProofStep],
    choices: &'p [SurfacePathChoice],
    terminal_choices: Option<&'p Result<Vec<SurfacePathChoice>, String>>,
    step: usize,
    choice: usize,
    inside_finishing_arm: bool,
    boolean_return: Option<bool>,
}

impl<'p> SurfacePathCursor<'p> {
    fn steps(&self) -> &'p [ProofStep] {
        &self.steps[self.step..]
    }

    fn choices(&self) -> &'p [SurfacePathChoice] {
        &self.choices[self.choice..]
    }
}

fn synthesize_surface_cursors(paths: Vec<SurfacePathCursor<'_>>) -> Result<Vec<ProofStep>, String> {
    if paths.is_empty() {
        return Ok(Vec::new());
    }
    // A joined cursor owns one suffix. Expand its retained arm bodies
    // beside the private paths, then emit the suffix exactly once.
    if let Some((index, joined, group)) = paths.iter().enumerate().find_map(|(i, path)| {
        let choice = path.choices().first()?;
        let SurfacePathSelector::Joined(group) = &choice.selector else {
            return None;
        };
        Some((i, choice, group))
    }) {
        let tail = paths[index];
        let prefix = tail
            .steps
            .get(tail.step..joined.tactic_offset)
            .ok_or("invalid join offset")?;

        let arms = group
            .bodies
            .iter()
            .map(|(steps, choices)| {
                let mut choices = choices.clone();
                for choice in &mut choices {
                    choice.tactic_offset += prefix.len();
                    if let Some(end) = &mut choice.scope_end {
                        end.step_offset += prefix.len();
                    }
                }
                ([prefix, steps.as_slice()].concat(), choices)
            })
            .collect::<Vec<_>>();
        // A later split can give several cursors the same completed
        // join. Factor out that join before synthesizing its successors.
        let mut tails = Vec::new();
        let mut cursors = Vec::new();
        for mut path in paths {
            if let Some(first) = path.choices().first()
                && matches!(first.selector, SurfacePathSelector::Joined(..))
                && first.occurrence == joined.occurrence
            {
                if first.selector != joined.selector
                    || path.steps.get(path.step..first.tactic_offset) != Some(prefix)
                {
                    return Err("inconsistent evidence for a shared outcome join".into());
                }
                if group.exit == ScopeCompletion::Rejoin {
                    path.step = first.tactic_offset;
                    path.choice += 1;
                    tails.push(path);
                }
            } else {
                cursors.push(path);
            }
        }
        for (steps, choices) in &arms {
            cursors.push(SurfacePathCursor {
                steps,
                choices,
                step: 0,
                choice: 0,
                terminal_choices: None,
                inside_finishing_arm: false,
                boolean_return: None,
            });
        }
        let mut result = synthesize_surface_cursors(cursors)?;
        result.extend(synthesize_surface_cursors(tails)?);
        return Ok(result);
    }
    // Retain the splits that bind names used by the arm's tactics.
    if paths.len() == 1
        && !paths[0].choices().iter().any(|choice| {
            choice
                .scope_end
                .is_some_and(|end| end.keep_scope || end.exit != ScopeCompletion::Rejoin)
                || matches!(
                    &choice.selector,
                    SurfacePathSelector::Joined(..)
                        | SurfacePathSelector::MatchArm(..)
                        | SurfacePathSelector::IfEnsuring(..)
                        | SurfacePathSelector::Disjunction(_, Some(_))
                        | SurfacePathSelector::Open(..)
                )
        })
    {
        return Ok(paths[0].steps().to_vec());
    }
    if paths.iter().all(|path| path.choices().is_empty()) {
        if paths
            .windows(2)
            .all(|pair| pair[0].steps() == pair[1].steps())
        {
            return Ok(paths[0].steps().to_vec());
        }
        if let Some(split) =
            boolean_return_split(paths.iter().map(|path| (path.boolean_return, path.steps())))
        {
            return Ok(vec![split?]);
        }
        // A return expression can split execution within one leaf of the
        // written proof. Use those choices at that leaf, after the recorded
        // proof cases have routed each sibling to its own return statement.
        if paths.iter().any(|path| {
            path.terminal_choices
                .is_some_and(|choices| !matches!(choices, Ok(choices) if choices.is_empty()))
        }) {
            // The generated return-expression cases each carry a complete
            // contract suffix. All their guards precede that suffix.
            let suffixes = paths
                .iter()
                .map(|path| finishing_suffix(path.steps()))
                .collect::<Vec<_>>();
            let paths = paths
                .into_iter()
                .zip(&suffixes)
                .map(|(path, steps)| {
                    let choices = path
                        .terminal_choices
                        .map_or(Ok(&[][..]), |choices| choices.as_deref())
                        .map_err(Clone::clone)?;
                    Ok(SurfacePathCursor {
                        steps,
                        choices,
                        terminal_choices: None,
                        step: 0,
                        choice: 0,
                        inside_finishing_arm: path.inside_finishing_arm,
                        boolean_return: path.boolean_return,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            return synthesize_surface_cursors(paths);
        }
    }
    let first_choice = paths
        .first()
        .and_then(|path| path.choices().first())
        .ok_or_else(|| "distinct certified paths have no surface branch condition".to_string())?;
    let shared_offset = first_choice
        .tactic_offset
        .checked_sub(paths[0].step)
        .ok_or_else(|| "surface branch offset precedes its path's position".to_string())?;
    let prefix = paths[0]
        .steps()
        .get(..shared_offset)
        .ok_or_else(|| "surface branch offset exceeds its tactic trace".to_string())?;

    let mut then_paths = Vec::new();
    let mut else_paths = Vec::new();
    let mut arm_paths = match &first_choice.selector {
        SurfacePathSelector::MatchArm(source, _) => vec![Vec::new(); source.arm_count()],
        _ => Vec::new(),
    };
    for mut path in paths.iter().copied() {
        let choice = path
            .choices()
            .first()
            .ok_or_else(|| "only some certified paths contain a branch condition".to_string())?;
        if choice.occurrence != first_choice.occurrence
            || !choice.selector.same_split(&first_choice.selector)
            || choice.tactic_offset.checked_sub(path.step) != Some(shared_offset)
            || path.steps().get(..shared_offset) != Some(prefix)
        {
            return Err("certified paths do not share one branch prefix".to_string());
        }
        path.step += shared_offset;
        path.choice += 1;
        if let SurfacePathSelector::MatchArm(_, arm) = choice.selector {
            arm_paths
                .get_mut(arm)
                .ok_or_else(|| "a match path names an arm the match does not have".to_string())?
                .push(path);
        } else if choice.value {
            then_paths.push(path);
        } else {
            else_paths.push(path);
        }
    }
    let mut prefix = prefix.to_vec();

    if let SurfacePathSelector::Open(resource) = &first_choice.selector {
        let (body, continuations) = synthesize_scoped_body(then_paths)?;
        prefix.push(ProofStep::Open {
            resource: (**resource).clone(),
            proof: body,
            deferred_tail: None,
        });
        prefix.extend(synthesize_surface_cursors(continuations)?);
        return Ok(prefix);
    }

    // A match keeps every arm, so its binders stay bound; an arm no path
    // reached is pruned.
    if let SurfacePathSelector::MatchArm(source, _) = &first_choice.selector {
        let scoped = first_choice.scope_end.is_some();
        let mut continuations = Vec::new();
        let proofs = arm_paths
            .into_iter()
            .map(|paths| {
                if paths.is_empty() {
                    Ok(ProofCertificate::pruned_execution_arm())
                } else if scoped {
                    let (body, rest) = synthesize_scoped_body(paths)?;
                    continuations.extend(rest);
                    Ok(*body)
                } else {
                    ProofCertificate::from_steps_checking_arithmetic_later(
                        synthesize_surface_cursors(paths)?,
                    )
                    .map_err(|error| error.raw_summary().to_string())
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut steps = prefix;
        steps.push(source.certificate_step(source.ensuring.clone(), proofs));
        if scoped {
            steps.extend(synthesize_surface_cursors(continuations)?);
        }
        return Ok(steps);
    }

    // A preceding execution split can already isolate a private arm.
    // Keep a written interface even for a single selected arm, since
    // an inner `finish` can target it before this arm leaves for the contract.
    if matches!(
        &first_choice.selector,
        SurfacePathSelector::Proposition(_) | SurfacePathSelector::Disjunction(_, None)
    ) && (then_paths.is_empty() || else_paths.is_empty())
    {
        let chosen = if then_paths.is_empty() {
            &else_paths
        } else {
            &then_paths
        };
        if chosen.len() == 1
            && chosen[0].choices[chosen[0].choice - 1]
                .scope_end
                .is_some_and(|end| end.exit == ScopeCompletion::Private && !end.keep_scope)
        {
            let mut arm = synthesize_surface_cursors(chosen.clone())?;
            if let Some(marker) = arm
                .iter()
                .position(|step| matches!(step, ProofStep::Finish))
            {
                // Eliding a decided inner split still leaves its enclosing
                // logical arm responsible for switching to the contract.
                if !chosen[0].inside_finishing_arm {
                    arm.remove(marker);
                }
                prefix.extend(arm);
                return Ok(prefix);
            }
        }
    }

    let needs_scope = then_paths.iter().chain(&else_paths).any(|path| {
        path.choices[path.choice - 1]
            .scope_end
            .is_some_and(|end| end.keep_scope || end.exit != ScopeCompletion::Rejoin)
    });
    if matches!(
        first_choice.selector,
        SurfacePathSelector::IfEnsuring(..) | SurfacePathSelector::Disjunction(_, Some(_))
    ) || needs_scope
        && matches!(
            first_choice.selector,
            SurfacePathSelector::Proposition(_) | SurfacePathSelector::Disjunction(..)
        )
    {
        return synthesize_scoped_split(prefix, &first_choice.selector, then_paths, else_paths);
    }

    if then_paths.is_empty() {
        let mut tactics = prefix;
        tactics.extend(synthesize_surface_cursors(else_paths)?);
        return Ok(tactics);
    }
    if else_paths.is_empty() {
        let mut tactics = prefix;
        tactics.extend(synthesize_surface_cursors(then_paths)?);
        return Ok(tactics);
    }

    let mut steps = prefix;
    let then_proof = Box::new(
        ProofCertificate::from_steps_checking_arithmetic_later(synthesize_surface_cursors(
            then_paths,
        )?)
        .map_err(|error| error.raw_summary().to_string())?,
    );
    let else_proof = Box::new(
        ProofCertificate::from_steps_checking_arithmetic_later(synthesize_surface_cursors(
            else_paths,
        )?)
        .map_err(|error| error.raw_summary().to_string())?,
    );
    steps.push(match first_choice.selector.clone() {
        SurfacePathSelector::Proposition(condition) => ProofStep::If {
            ensuring: None,
            condition,
            then_proof,
            else_proof,
        },
        SurfacePathSelector::Disjunction(disjunction, None) => ProofStep::Cases {
            disjunction,
            ensuring: None,
            left_proof: then_proof,
            right_proof: else_proof,
        },
        SurfacePathSelector::CallOutcome => {
            return Err("call paths require the retained frontier outcomes arms".to_string());
        }
        SurfacePathSelector::Joined(..)
        | SurfacePathSelector::MatchArm(..)
        | SurfacePathSelector::IfEnsuring(..)
        | SurfacePathSelector::Disjunction(_, Some(_))
        | SurfacePathSelector::Open(..) => {
            unreachable!("scoped splits synthesize above")
        }
    });
    Ok(steps)
}

/// Keep bindings local to their arm and emit the checked continuation after
/// the source scope, including when different outcomes select different arms.
fn synthesize_scoped_split<'p>(
    mut prefix: Vec<ProofStep>,
    selector: &SurfacePathSelector,
    then_paths: Vec<SurfacePathCursor<'p>>,
    else_paths: Vec<SurfacePathCursor<'p>>,
) -> Result<Vec<ProofStep>, String> {
    let (then_proof, mut continuations) = synthesize_scoped_body(then_paths)?;
    let (else_proof, else_continuations) = synthesize_scoped_body(else_paths)?;
    continuations.extend(else_continuations);
    let (condition, ensuring) = match selector {
        SurfacePathSelector::Proposition(condition) => (condition, None),
        SurfacePathSelector::IfEnsuring(condition, assertions) => {
            (condition, Some(assertions.to_vec()))
        }
        SurfacePathSelector::Disjunction(disjunction, assertions) => {
            prefix.push(ProofStep::Cases {
                disjunction: disjunction.clone(),
                ensuring: assertions.as_ref().map(|assertions| assertions.to_vec()),
                left_proof: then_proof,
                right_proof: else_proof,
            });
            prefix.extend(synthesize_surface_cursors(continuations)?);
            return Ok(prefix);
        }
        _ => unreachable!("a scoped split requires a proposition"),
    };
    prefix.push(ProofStep::If {
        ensuring,
        condition: condition.clone(),
        then_proof,
        else_proof,
    });
    prefix.extend(synthesize_surface_cursors(continuations)?);
    Ok(prefix)
}

/// Split each path at the checked end of this lexical scope.
fn synthesize_scoped_body(
    paths: Vec<SurfacePathCursor<'_>>,
) -> Result<(Box<ProofCertificate>, Vec<SurfacePathCursor<'_>>), String> {
    let mut bodies = Vec::with_capacity(paths.len());
    let mut continuations = Vec::with_capacity(paths.len());
    for path in paths {
        let end = path.choices[path.choice - 1]
            .scope_end
            .ok_or_else(|| "a retained proof scope has no checked end".to_string())?;
        if end.exit == ScopeCompletion::Private {
            // Its contract closer belongs to the private arm.
            bodies.push(SurfacePathCursor {
                inside_finishing_arm: path.inside_finishing_arm
                    || !matches!(
                        path.choices[path.choice - 1].selector,
                        SurfacePathSelector::Open(_)
                    ),
                ..path
            });
            continue;
        }
        let choice_end = path.choice + end.nested_choices;
        bodies.push(SurfacePathCursor {
            steps: &path.steps[..end.step_offset],
            choices: &path.choices[..choice_end],
            ..path
        });
        if end.exit == ScopeCompletion::Rejoin {
            continuations.push(SurfacePathCursor {
                step: end.step_offset,
                choice: choice_end,
                ..path
            });
        }
    }
    let body =
        ProofCertificate::from_steps_checking_arithmetic_later(synthesize_surface_cursors(bodies)?)
            .map_err(|error| error.raw_summary().to_string())?;
    Ok((Box::new(body), continuations))
}

// A suffix routed through an enclosing return split may already start
// with its switch to the private contract proof.
fn finishing_suffix(steps: &[ProofStep]) -> Vec<ProofStep> {
    let mut arm = vec![ProofStep::Finish];
    arm.extend_from_slice(steps.strip_prefix(&[ProofStep::Finish]).unwrap_or(steps));
    arm
}

/// Distinguish certificates checked at the same surface leaf by the
/// literal Boolean result of each completed execution. Each result must
/// determine one suffix on its own.
pub(super) fn boolean_return_split<'a>(
    paths: impl Iterator<Item = (Option<bool>, &'a [ProofStep])>,
) -> Option<Result<ProofStep, String>> {
    let mut arms = [None, None];
    for (result, steps) in paths {
        let arm = &mut arms[usize::from(!result?)];
        if arm.is_some_and(|previous| previous != steps) {
            return None;
        }
        *arm = Some(steps);
    }
    let [Some(then_steps), Some(else_steps)] = arms else {
        return None;
    };
    let admit = |steps: &[ProofStep]| {
        // These are complete outcome proofs, including the contract closers.
        let arm = finishing_suffix(steps);
        ProofCertificate::from_steps_checking_arithmetic_later(arm)
            .map(Box::new)
            .map_err(|error| error.raw_summary().to_string())
    };
    Some((|| {
        Ok(ProofStep::If {
            ensuring: None,
            condition: crate::surface::bool_truth(SyntaxTerm::ProgramExpression(
                ProgramExpression::Variable(crate::kernel::BindingName::ContractResult),
            )),
            then_proof: admit(then_steps)?,
            else_proof: admit(else_steps)?,
        })
    })())
}

/// The representation a scoped resource operation must restore on exit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum OpenResourceRestoration {
    Declared { preserve_exposed_body: bool },
    Named(Arc<crate::kernel::ResourceInstance>),
    Iterated(Arc<crate::kernel::IteratedStep>),
}

/// A private exit inherits the openings it passed and the checked tails
/// of scopes it already left. Only still-open scopes need restoration.
#[derive(Clone)]
pub(super) struct ReturnScopeEvidence {
    pub(super) restoration: OpenResourceRestoration,
    pub(super) closed: Option<Arc<ProofCertificate>>,
}

/// Where expansion records the restoration of a scope that crossed a return.
#[derive(Clone, Copy)]
pub(super) enum RestorationOutput {
    Inline,
    DeferredBody,
    /// The iteration certificate already contains the entire lexical scope.
    Iteration,
}

#[derive(Clone)]
pub(super) enum PostExecutionTactic {
    /// A written leaf the post-execution context admits
    /// (`SourceContext::PostExecution`). It applies as the one checked step
    /// `ProofStep::from_leaf_tactic` gives it, exactly as in every other
    /// context that admits it.
    Leaf(ProofTactic),
    Both(ProofTactic),
    /// A fold or user tactic application with written obligation proofs.
    ResourceStepProved(ProofTactic),
    Open {
        resource: Arc<OpenTarget>,
        // An inline scope schedules its body in the surrounding sequence.
        // Both forms register the restoration as soon as the scope opens.
        body: Option<DeferredArm>,
        close: Arc<DeferredPostExecutionTactic>,
    },
    CloseOpen {
        resource: OpenTarget,
        /// A frontier scope has a template already. A scope opened on the
        /// outcome takes its template from the live scope stack.
        restoration: Option<OpenResourceRestoration>,
        output: RestorationOutput,
    },
    Apply(TheoremApplication),
    Have(ProofHave),
    /// A sole surviving arm checks its interface on each reached outcome.
    Ensuring(Arc<[ProofAssertion]>),
    /// Deferred proof split. Finalization follows an existing outcome
    /// decision or checks a local join against the opened resource state.
    If {
        condition: SyntaxProposition,
        /// The arms are the two sides of `condition`, a `cases` disjunction,
        /// rather than `condition` and its negation.
        disjunction: bool,
        /// A terminal join routes its deferred operations through this exact
        /// checked decision. Written post-execution cases have no such route.
        execution_route: Option<usize>,
        ensuring: Option<Arc<DeferredPostExecutionTactic>>,
        then_tactics: DeferredArm,
        else_tactics: DeferredArm,
    },
    /// Route proof operations deferred inside the arms of a checked call split.
    CallOutcomes {
        returned_tactics: DeferredArm,
        threw_tactics: DeferredArm,
    },
    /// A constructor `match` scheduled after terminal execution: each
    /// outcome path takes the arm its checked constructor case records,
    /// with that arm's field bindings.
    Match {
        source: Arc<ProofMatch>,
        arms: Vec<DeferredArm>,
    },
    /// The implicit closer on the pending claims: `close()`, then the rest of
    /// the closer's search on each claim `close()` leaves open.
    ImplicitSolve,
    Solve,
    Deduce(ProofDeduce),
}

/// One arm of a deferred control tactic. A terminal join nests the arms it
/// joins under a new node; sharing them keeps that nesting constant per join
/// instead of copying every deeper join's arms again.
pub(super) type DeferredArm = Arc<Vec<DeferredPostExecutionTactic>>;

/// Value names introduced by a source tactic applied during outcome checking.
pub(super) fn deferred_value_binders(tactic: &ProofTactic) -> impl Iterator<Item = &String> {
    let tactic = tactic.written();
    let (obtains, witnesses) = match tactic {
        ProofTactic::LetSatisfy(binding) => (binding.bindings.as_slice(), &[][..]),
        ProofTactic::UnfoldWitnesses { names, .. } => (&[][..], names.as_slice()),
        _ => (&[][..], &[][..]),
    };
    let pattern = match tactic {
        ProofTactic::UnfoldResource(ResourceClause::Named { binding, .. })
        | ProofTactic::UnfoldWitnesses {
            resource: ResourceClause::Named { binding, .. },
            ..
        } => binding.child_bindings.as_deref().unwrap_or_default(),
        _ => &[],
    };
    obtains
        .iter()
        .map(|(name, _)| name)
        .chain(witnesses.iter().map(|(_, name)| name))
        .chain(pattern.iter().map(|(_, name, _)| name))
}

#[derive(Clone, Default)]
pub(super) struct DeferredValueBindings {
    names: PersistentBinderMap<()>,
}

impl DeferredValueBindings {
    pub(super) fn record(&mut self, tactic: &ProofTactic) {
        for name in deferred_value_binders(tactic) {
            self.names.insert(name.clone(), ());
        }
    }
}

/// Collects the names a `have` and its written proof read; see
/// [`collect_script_referenced_names`].
fn collect_have_referenced_names(have: &ProofHave, names: &mut BTreeSet<String>) -> bool {
    crate::surface::lowering::collect_click_proposition_referenced_names(&have.proposition, names);
    match &have.proof {
        SourceProof::Script(script) => collect_script_referenced_names(script, names),
        SourceProof::Default | SourceProof::Tactic(_) => true,
    }
}

/// Collects the names a written proof script reads into `names`, walking each
/// tactic once. Returns `false` when the script holds a tactic whose operands
/// this walk does not read; the caller then treats the script as reading
/// every deferred binding.
fn collect_script_referenced_names(tactics: &[ProofTactic], names: &mut BTreeSet<String>) -> bool {
    use crate::surface::lowering::{
        collect_click_proposition_referenced_names as proposition,
        collect_contract_expression_referenced_names as term,
    };
    let mut complete = true;
    for tactic in tactics {
        complete &= match tactic.written() {
            ProofTactic::Have(have) => collect_have_referenced_names(have, names),
            ProofTactic::If(split) => {
                proposition(&split.condition, names);
                split.ensuring.is_none()
                    && collect_script_referenced_names(&split.then_tactics, names)
                    && collect_script_referenced_names(&split.else_tactics, names)
            }
            ProofTactic::Cases(cases) => {
                cases.ensuring.is_none()
                    && cases.arms().iter().all(|arm| {
                        proposition(arm.assumption(), names);
                        collect_script_referenced_names(arm.tactics(), names)
                    })
            }
            ProofTactic::Both(both) => {
                collect_script_referenced_names(&both.left_tactics, names)
                    && collect_script_referenced_names(&both.right_tactics, names)
            }
            ProofTactic::All(all) => all.arms.iter().all(|arm| {
                proposition(&arm.proposition, names);
                collect_script_referenced_names(&arm.tactics, names)
            }),
            ProofTactic::ApplyFact(fact) | ProofTactic::Rewrite(fact) => {
                proposition(fact, names);
                true
            }
            ProofTactic::ApplyFactUsing { fact, premises } => {
                proposition(fact, names);
                premises
                    .iter()
                    .for_each(|premise| proposition(premise, names));
                true
            }
            ProofTactic::ArithmeticUsing(premises) => {
                premises
                    .iter()
                    .for_each(|premise| proposition(premise, names));
                true
            }
            ProofTactic::Deduce(deduce) => {
                deduce
                    .premises
                    .iter()
                    .for_each(|premise| proposition(premise, names));
                true
            }
            ProofTactic::ApplyTheorem(application) => {
                application
                    .arguments
                    .iter()
                    .for_each(|argument| term(argument, names));
                true
            }
            ProofTactic::PlannedStep(step) => {
                let super::super::proof_certificate::ProofStep::ApplyPlannedTheorem {
                    application,
                    premises,
                } = step.as_ref()
                else {
                    return false;
                };
                application
                    .arguments
                    .iter()
                    .for_each(|argument| term(argument, names));
                premises
                    .iter()
                    .for_each(|premise| proposition(premise, names));
                true
            }
            ProofTactic::Instantiate {
                quantified,
                arguments,
            } => {
                proposition(quantified, names);
                arguments.iter().for_each(|argument| term(argument, names));
                true
            }
            ProofTactic::Witness(witness) => {
                witness.values().for_each(|value| term(value, names));
                true
            }
            ProofTactic::Close
            | ProofTactic::CloseByFact
            | ProofTactic::CloseUnreachable
            | ProofTactic::Solve
            | ProofTactic::ImplicitSolve
            | ProofTactic::Intro
            | ProofTactic::Enumerate => true,
            _ => false,
        };
        if !complete {
            return false;
        }
    }
    complete
}

impl PostExecutionTactic {
    pub(super) fn have(&self) -> Option<&ProofHave> {
        match self {
            Self::Have(have) => Some(have),
            _ => None,
        }
    }

    pub(super) fn reads_deferred_binding(&self, bindings: &DeferredValueBindings) -> bool {
        if bindings.names.is_empty() {
            return false;
        }
        let mut names = BTreeSet::new();
        match self {
            Self::If {
                condition,
                execution_route: None,
                ..
            } => {
                crate::surface::lowering::collect_click_proposition_referenced_names(
                    condition, &mut names,
                );
            }
            // The stated goal can be independent of a binding its written
            // proof reads, as a fact join's is of its split: read the
            // script too, so that proof is checked once the binding exists.
            Self::Have(have) => {
                if !collect_have_referenced_names(have, &mut names) {
                    return true;
                }
            }
            Self::Match { source, .. } => {
                crate::surface::lowering::collect_contract_expression_referenced_names(
                    &source.scrutinee,
                    &mut names,
                );
            }
            _ => return false,
        }
        names.iter().any(|name| bindings.names.contains_key(name))
    }

    /// The deferred tactics written in this control tactic's arms, every
    /// arm in source order; empty for a leaf.
    pub(super) fn nested_tactics(&self) -> impl Iterator<Item = &DeferredPostExecutionTactic> {
        let arms: Vec<&[DeferredPostExecutionTactic]> = match self {
            Self::If {
                then_tactics,
                else_tactics,
                ..
            } => vec![then_tactics.as_slice(), else_tactics.as_slice()],
            Self::CallOutcomes {
                returned_tactics,
                threw_tactics,
                ..
            } => vec![returned_tactics.as_slice(), threw_tactics.as_slice()],
            Self::Match { arms, .. } => arms.iter().map(|arm| arm.as_slice()).collect(),
            Self::Open {
                body: Some(body), ..
            } => vec![body.as_slice()],
            _ => Vec::new(),
        };
        arms.into_iter().flatten()
    }
}

#[derive(Clone)]
pub(super) struct PlannedLoopReturns {
    pub(super) paths: Arc<Vec<Arc<LoopReturnProof>>>,
    pub(super) entry_facts: PureFactStore,
}

/// Surface ownership of one returned loop path. It grants no proof authority:
/// finalization still checks the kernel outcome and all contract obligations.
#[derive(Clone)]
pub(super) struct LoopReturnProof {
    pub(super) otherwise: Option<Arc<FinishingLoopOutcome>>,
    pub(super) loop_index: usize,
    pub(super) source_occurrence: Option<usize>,
    pub(super) owners: PersistentSequence<(usize, usize)>,
    pub(super) arm_route: Vec<(usize, usize)>,
    pub(super) tactics: PersistentSequence<DeferredPostExecutionTactic>,
    pub(super) capture: Option<DeferredTacticCapture>,
    pub(super) batch_captures: imbl::OrdMap<usize, DeferredTacticCapture>,
}

#[derive(Clone)]
pub(super) struct FinishingLoopOutcome {
    pub(super) evidence: OutcomeEvidence,
    pub(super) facts: PureFactStore,
    pub(super) ordinal: usize,
    pub(super) branch_path: Option<Vec<bool>>,
}

#[derive(Clone)]
pub(super) struct DeferredPostExecutionTactic {
    pub(super) lexical_bindings: Option<LexicalScope>,
    /// Whether case preparation must leave this proposition for the ordered
    /// outcome checker, which has the bindings produced by earlier obtains.
    pub(super) reads_deferred_binding: bool,
    pub(super) tactic_index: usize,
    pub(super) source_index: usize,
    pub(super) tactic: PostExecutionTactic,
}

impl DeferredPostExecutionTactic {
    pub(super) fn scope_body(&self) -> Option<(&[Self], &Self)> {
        match &self.tactic {
            PostExecutionTactic::Open {
                body: Some(body),
                close,
                ..
            } => Some((body, close)),
            _ => None,
        }
    }

    pub(super) fn interface_check(
        assertions: Option<&[ProofAssertion]>,
        tactic_index: usize,
    ) -> Option<Arc<Self>> {
        let assertions = assertions?;
        Some(Arc::new(Self {
            lexical_bindings: None,
            reads_deferred_binding: false,
            tactic_index,
            source_index: usize::MAX,
            tactic: PostExecutionTactic::Ensuring(Arc::from(assertions)),
        }))
    }
}

#[cfg(test)]
mod proof_fact_store_tests {
    use super::*;

    #[test]
    fn nested_return_routes_share_one_finish_at_the_leaf() {
        let mut steps = vec![ProofStep::Finish];
        append_surface_tactics_by_leaf(
            &mut steps,
            &[vec![ProofTactic::Finish, ProofTactic::CloseByFact]],
            None,
        )
        .unwrap();
        assert!(matches!(
            steps.as_slice(),
            [ProofStep::Finish, ProofStep::CloseByFact]
        ));
    }

    #[test]
    fn outcome_suffix_placement_skips_pruned_arms_in_linear_work() {
        fn branch(then_proof: ProofCertificate, else_proof: ProofCertificate) -> ProofStep {
            ProofStep::If {
                condition: SyntaxProposition::Comparison {
                    left: SyntaxTerm::IntegerLiteral("0".into()),
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::IntegerLiteral("0".into()),
                },
                ensuring: None,
                then_proof: Box::new(then_proof),
                else_proof: Box::new(else_proof),
            }
        }
        fn tree(count: usize) -> ProofCertificate {
            if count == 1 {
                return ProofCertificate::from_steps(vec![branch(
                    ProofCertificate::from_steps(Vec::new()).unwrap(),
                    ProofCertificate::pruned_execution_arm(),
                )])
                .unwrap();
            }
            ProofCertificate::from_steps(vec![branch(tree(count / 2), tree(count / 2))]).unwrap()
        }
        for count in [16, 64, 256] {
            for common in [true, false] {
                let mut steps = tree(count).into_steps();
                let suffixes = (0..count)
                    .map(|index| {
                        vec![ProofTactic::PointLet {
                            name: if common {
                                "shared".into()
                            } else {
                                index.to_string()
                            },
                            point: crate::surface::ProgramPointRef {
                                region: crate::surface::CodeRegionRef::Region(0),
                                kind: crate::surface::ProgramPointKind::Entry,
                            },
                        }]
                    })
                    .collect::<Vec<_>>();
                SURFACE_LEAF_VISITS.with(|visits| visits.set(0));
                append_surface_tactics_by_leaf(&mut steps, &suffixes, None).unwrap();
                let visits = SURFACE_LEAF_VISITS.with(std::cell::Cell::get);
                assert!(visits <= 4 * count, "{count} leaves: {visits} visits");
                let mut pending = vec![steps.as_slice()];
                let mut live = 0;
                let mut pruned = 0;
                while let Some(steps) = pending.pop() {
                    if let [
                        ProofStep::If {
                            then_proof,
                            else_proof,
                            ..
                        },
                    ] = steps
                    {
                        for proof in [else_proof, then_proof] {
                            if proof.is_pruned_execution_arm() {
                                assert!(proof.steps().is_empty());
                                pruned += 1;
                            } else {
                                pending.push(proof.steps());
                            }
                        }
                    } else {
                        let [ProofStep::PointLet { name: value, .. }] = steps else {
                            panic!("live leaf lost its closer");
                        };
                        assert_eq!(
                            value,
                            &if common {
                                "shared".into()
                            } else {
                                live.to_string()
                            }
                        );
                        live += 1;
                    }
                }
                assert_eq!((live, pruned), (count, count));
            }
        }
    }

    #[test]
    fn call_outcome_closers_keep_independent_certificates() {
        let mut steps = vec![ProofStep::CallOutcomes {
            ensuring: None,
            payload_bindings: [None, None],
            returned_proof: Box::new(ProofCertificate::from_steps(Vec::new()).unwrap()),
            threw_proof: Box::new(ProofCertificate::from_steps(Vec::new()).unwrap()),
        }];
        append_surface_tactics_by_leaf(
            &mut steps,
            &[vec![ProofTactic::CloseByFact], vec![ProofTactic::Enumerate]],
            Some(&[false, true]),
        )
        .unwrap();
        let [
            ProofStep::CallOutcomes {
                returned_proof,
                threw_proof,
                ..
            },
        ] = steps.as_slice()
        else {
            panic!("distinct call edges must retain the existing call split");
        };
        assert_eq!(returned_proof.steps(), &[ProofStep::Enumerate]);
        assert_eq!(threw_proof.steps(), &[ProofStep::CloseByFact]);
    }

    #[test]
    fn persistent_sequence_forks_share_history_and_preserve_order() {
        let mut sequence = PersistentSequence::default();
        for value in 0..4096 {
            sequence.push(value);
        }
        let ancestor = sequence.clone();
        assert!(sequence.shares_tail_with(&ancestor));

        sequence.push(4096);

        assert_eq!(
            ancestor.iter().copied().collect::<Vec<_>>(),
            (0..4096).collect::<Vec<_>>()
        );
        assert_eq!(
            sequence.iter().copied().collect::<Vec<_>>(),
            (0..=4096).collect::<Vec<_>>()
        );
        assert!(!sequence.shares_tail_with(&ancestor));
        assert_eq!(ancestor.tail_strong_count(), Some(2));
    }

    #[test]
    fn persistent_sequence_drops_large_shared_histories_iteratively() {
        let mut sequence = PersistentSequence::default();
        for value in 0..16_384 {
            sequence.push(value);
        }
        let ancestor = sequence.clone();
        sequence.push(16_384);

        drop(sequence);
        assert_eq!(ancestor.len(), 16_384);
        drop(ancestor);
    }

    #[test]
    fn execution_frontier_forks_share_remaining_c_and_continuation_history() {
        for size in [16_u32, 64, 256, 1024, 4096] {
            let mut statement = ProgramStatement::Skip;
            for _ in 0..size {
                statement = program_seq(ProgramStatement::Skip, statement);
            }
            let remaining = Arc::new(statement);
            let mut frontier = ExecutionFrontier {
                position: FrontierPosition::StatementEntry {
                    remaining: remaining.clone(),
                },
                continuations: PersistentSequence::default(),
                ..ExecutionFrontier::default()
            };
            frontier.continuations.push(ProofExecutionContinuation {
                loop_control: None,
                remaining: Some(remaining.clone()),
                next_statement_index: 1,
                switch_exit: None,
                exceptional: None,
            });
            let ancestor = frontier.clone();

            let (
                FrontierPosition::StatementEntry {
                    remaining: fork_remaining,
                },
                FrontierPosition::StatementEntry {
                    remaining: ancestor_remaining,
                },
            ) = (&frontier.position, &ancestor.position)
            else {
                panic!("test frontiers should remain at statement entry")
            };
            assert!(Arc::ptr_eq(fork_remaining, ancestor_remaining));
            assert!(
                frontier
                    .continuations
                    .shares_tail_with(&ancestor.continuations),
                "size {size} frontier clone copied its continuation history"
            );

            frontier.continuations.push(ProofExecutionContinuation {
                loop_control: None,
                remaining: Some(remaining.clone()),
                next_statement_index: 2,
                switch_exit: None,
                exceptional: None,
            });
            assert!(
                frontier
                    .continuations
                    .tail_parent_is(&ancestor.continuations),
                "the local continuation should point to the shared ancestor tail"
            );
            assert_eq!(ancestor.continuations.len(), 1);
            assert_eq!(frontier.continuations.len(), 2);
            assert_eq!(
                frontier
                    .continuations
                    .pop()
                    .expect("local continuation")
                    .next_statement_index,
                2
            );
            assert!(
                frontier
                    .continuations
                    .shares_tail_with(&ancestor.continuations),
                "popping the local suffix should restore the shared ancestor stack"
            );
        }
    }

    #[test]
    fn persistent_ordered_set_forks_and_local_insertions_scale_logarithmically() {
        for size in [16_u32, 64, 256, 1024, 4096] {
            let mut set = PersistentOrderedSet::default();
            for value in 0..size {
                assert!(set.insert(value));
            }
            let ancestor = set.clone();
            assert!(set.shares_storage_with(&ancestor));

            let before = persistent_node_allocations();
            assert!(set.insert(size));
            let allocations = persistent_node_allocations() - before;
            let logarithmic_height = (u32::BITS - size.leading_zeros()) as usize;
            let allocation_bound = 4 * logarithmic_height + 8;
            assert!(
                allocations <= allocation_bound,
                "size {size} local insertion allocated {allocations} set nodes (bound {allocation_bound})"
            );
            assert!(!ancestor.contains(&size));
            assert!(set.contains(&size));
            assert_eq!(
                set.iter().copied().collect::<Vec<_>>(),
                (0..=size).collect::<Vec<_>>()
            );

            let before_duplicate = persistent_node_allocations();
            assert!(!set.insert(size));
            assert_eq!(persistent_node_allocations(), before_duplicate);
        }
    }

    #[test]
    fn ordered_set_introduced_since_reports_only_new_members() {
        let mut set = PersistentOrderedSet::default();
        set.insert(1u32);
        set.insert(2);
        let ancestor = set.clone();
        set.insert(3);
        set.insert(2);
        set.insert(4);

        assert_eq!(set.introduced_since(&ancestor), Some(vec![3, 4]));
        assert_eq!(ancestor.introduced_since(&ancestor), Some(Vec::new()));
        assert_eq!(ancestor.introduced_since(&set), None);
    }

    #[test]
    fn shared_vec_suffix_since_reports_the_appended_entries() {
        let mut history = crate::kernel::proof::SharedVec::from(vec![1u32, 2]);
        let ancestor = history.clone();
        history.push(3);
        history.push(4);

        assert_eq!(history.suffix_since(&ancestor), Some(&[3u32, 4][..]));
        assert_eq!(ancestor.suffix_since(&ancestor), Some(&[][..]));
        assert_eq!(ancestor.suffix_since(&history), None);
    }
}

pub(super) fn post_execution_tactic_timing(
    post_tactic: &PostExecutionTactic,
) -> (&'static str, &'static str) {
    match post_tactic {
        PostExecutionTactic::Both(_) => ("all", "control"),
        PostExecutionTactic::Apply(_) => ("apply", "smart"),
        PostExecutionTactic::Have(have) => (
            "have",
            if super::surface_construction::have_proof_is_smart_solve(&have.proof) {
                "smart"
            } else {
                "control"
            },
        ),
        PostExecutionTactic::Solve => ("solve", "smart"),
        PostExecutionTactic::Deduce(_) => ("deduce", "smart"),
        PostExecutionTactic::ImplicitSolve => ("implicit tail", "smart"),
        // `arithmetic()` searches for its certificate.
        PostExecutionTactic::Leaf(tactic @ ProofTactic::ArithmeticUsing(_)) => {
            (tactic_name(tactic), "smart")
        }
        PostExecutionTactic::Leaf(tactic) => (tactic_name(tactic), "simple"),
        PostExecutionTactic::ResourceStepProved(tactic) => (tactic_name(tactic), "control"),
        PostExecutionTactic::Open { .. } | PostExecutionTactic::CloseOpen { .. } => {
            ("with", "control")
        }
        PostExecutionTactic::Ensuring(_) => ("ensuring", "simple"),
        PostExecutionTactic::If { .. } => ("if", "control"),
        PostExecutionTactic::CallOutcomes { .. } => ("outcomes", "control"),
        PostExecutionTactic::Match { .. } => ("match", "control"),
    }
}

/// The execution data that lowering and fixed-state proofs read: the
/// frontier, the recorded states and the surface spellings. Owners build it
/// from wherever they keep those fields, so consumers do not depend on the
/// check bag's layout.
#[derive(Clone, Copy)]
pub(super) struct ExecutionView<'a> {
    pub(super) frontier: &'a ExecutionFrontier,
    pub(super) recorded_states: &'a RecordedStates,
    pub(super) surface_propositions: &'a SurfacePropositionMap,
}

impl<'a> ExecutionView<'a> {
    pub(super) fn new(
        frontier: &'a ExecutionFrontier,
        recorded_states: &'a RecordedStates,
        surface_propositions: &'a SurfacePropositionMap,
    ) -> Self {
        ExecutionView {
            frontier,
            recorded_states,
            surface_propositions,
        }
    }
}

/// Route all return closers in one traversal of the retained certificate.
/// Looking up each loop by rescanning the whole proof would be quadratic in
/// a function with many independent returning loops.
pub(super) fn append_loop_return_closers(
    steps: &mut [ProofStep],
    returns: &[LoopReturnClosure],
    claim_index: Option<usize>,
) -> Result<(), ClickError> {
    // Exact addresses retained while building the iteration. Repeated
    // conditions and two matches on the same value have distinct slots.
    fn arm<'a>(
        mut steps: &'a mut Vec<ProofStep>,
        route: &[(usize, usize)],
    ) -> Result<&'a mut Vec<ProofStep>, ClickError> {
        for &(index, side) in route {
            crate::instrumentation::record_deterministic_work(1);
            let missing = || ClickError::new("loop return lost its checked arm");
            let proof = match steps.get_mut(index).ok_or_else(missing)? {
                ProofStep::If {
                    then_proof,
                    else_proof,
                    ..
                }
                | ProofStep::Branch {
                    then_proof,
                    else_proof,
                    ..
                }
                | ProofStep::Cases {
                    left_proof: then_proof,
                    right_proof: else_proof,
                    ..
                }
                | ProofStep::CallOutcomes {
                    returned_proof: then_proof,
                    threw_proof: else_proof,
                    ..
                } => {
                    if side == 0 {
                        then_proof
                    } else {
                        else_proof
                    }
                }
                ProofStep::Dispatch { arms, .. } => arms.get_mut(side).ok_or_else(missing)?,
                ProofStep::Match { arms, .. } => &mut arms.get_mut(side).ok_or_else(missing)?.proof,
                ProofStep::Open { proof, .. } if side == 0 => proof,
                ProofStep::Loop(clause) => clause.otherwise_proof.as_mut().ok_or_else(missing)?,
                _ => return Err(missing()),
            };
            steps = proof.steps_mut();
        }
        Ok(steps)
    }
    type LoopClosers<'a> =
        BTreeMap<(usize, Option<usize>), Vec<(&'a LoopReturnProof, Vec<ProofTactic>)>>;
    let mut by_loop = LoopClosers::new();
    for (returned, post, grouped, per_claim) in returns {
        let closer = claim_index.map_or(grouped, |index| &per_claim[index]);
        by_loop
            .entry((returned.loop_index, returned.source_occurrence))
            .or_default()
            .push((returned, post.iter().chain(closer).cloned().collect()));
    }
    fn visit(steps: &mut [ProofStep], by_loop: &mut LoopClosers<'_>) -> Result<(), ClickError> {
        for step in steps {
            crate::instrumentation::record_deterministic_work(1);
            match step {
                ProofStep::Loop(clause) => {
                    if let CodeRegion::Loop(index) = clause.region
                        && let Some(returns) = by_loop.remove(&(index, clause.source_occurrence))
                    {
                        for (returned, suffix) in returns {
                            let phase = if returned.otherwise.is_some() {
                                clause.otherwise_proof.as_mut()
                            } else {
                                clause.preserve_proof.as_mut()
                            }
                            .ok_or_else(|| {
                                ClickError::new("loop return lost its enclosing proof phase")
                            })?;
                            let target = arm(phase.steps_mut(), &returned.arm_route)?;
                            let certificate = ProofCertificate::from_proof_tactics(&suffix)
                                .map_err(|error| {
                                    ClickError::new(format!(
                                        "loop return closer is not simple: {error}"
                                    ))
                                })?;
                            if let Some(path) = returned
                                .otherwise
                                .as_ref()
                                .and_then(|guard| guard.branch_path.as_deref())
                                && !path.is_empty()
                            {
                                append_surface_steps_at_step_branch_path(
                                    target,
                                    path,
                                    certificate.into_steps(),
                                    true,
                                )
                                .map_err(ClickError::new)?;
                            } else {
                                target.extend(certificate.into_steps());
                            }
                        }
                    }
                    if let Some(preserve) = clause.preserve_proof.as_mut() {
                        visit(preserve.steps_mut(), by_loop)?;
                    }
                    if let Some(otherwise) = clause.otherwise_proof.as_mut() {
                        visit(otherwise.steps_mut(), by_loop)?;
                    }
                }
                ProofStep::If {
                    then_proof,
                    else_proof,
                    ..
                }
                | ProofStep::Branch {
                    then_proof,
                    else_proof,
                    ..
                }
                | ProofStep::Cases {
                    left_proof: then_proof,
                    right_proof: else_proof,
                    ..
                } => {
                    visit(then_proof.steps_mut(), by_loop)?;
                    visit(else_proof.steps_mut(), by_loop)?;
                }
                ProofStep::Open { proof, .. } => visit(proof.steps_mut(), by_loop)?,
                ProofStep::Dispatch { arms, .. } => {
                    for arm in arms {
                        visit(arm.steps_mut(), by_loop)?;
                    }
                }
                ProofStep::Match {
                    arms, continuation, ..
                } => {
                    for arm in arms {
                        visit(arm.proof.steps_mut(), by_loop)?;
                    }
                    if let Some(proof) = continuation {
                        visit(proof.steps_mut(), by_loop)?;
                    }
                }
                ProofStep::CallOutcomes {
                    returned_proof,
                    threw_proof,
                    ..
                } => {
                    visit(returned_proof.steps_mut(), by_loop)?;
                    visit(threw_proof.steps_mut(), by_loop)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    if by_loop.is_empty() {
        return Ok(());
    }
    visit(steps, &mut by_loop)?;
    if !by_loop.is_empty() {
        return Err(ClickError::new(
            "loop return lost its enclosing loop certificate",
        ));
    }
    Ok(())
}

type LoopReturnClosure = (
    Arc<LoopReturnProof>,
    Vec<ProofTactic>,
    Vec<ProofTactic>,
    Vec<Vec<ProofTactic>>,
);

/// The loop's provisional expansion was recorded during execution, before
/// its returned outcomes were checked. Complete that same capture now.
pub(super) fn complete_loop_return_expansion(
    capture: Option<&mut ExpansionCapture>,
    steps: &[ProofStep],
    returns: &[LoopReturnClosure],
) -> Result<(), ClickError> {
    let Some(capture) = capture else {
        return Ok(());
    };
    let Some(loop_index) = returns.iter().find_map(|(p, _, _, _)| {
        p.owners
            .iter()
            .find(|(_, source)| Some(*source) == capture.source_index)
            .map(|(index, _)| *index)
    }) else {
        return Ok(());
    };
    let step = checked_loop_step(steps, loop_index, capture.source_index)
        .ok_or_else(|| ClickError::new("selected loop return expansion lost its loop"))?;
    capture.result = Some(Ok(
        ProofCertificate::from_steps(vec![step.clone()])?.to_proof_tactics()
    ));
    Ok(())
}

pub(super) fn checked_loop_step(
    steps: &[ProofStep],
    index: usize,
    source: Option<usize>,
) -> Option<&ProofStep> {
    for step in steps {
        match step {
            ProofStep::Loop(clause)
                if clause.region == CodeRegion::Loop(index)
                    && source.is_none_or(|source| clause.source_occurrence == Some(source)) =>
            {
                return Some(step);
            }
            ProofStep::Loop(clause) => {
                if let Some(found) = clause
                    .preserve_proof
                    .as_ref()
                    .and_then(|proof| checked_loop_step(proof.steps(), index, source))
                    .or_else(|| {
                        clause
                            .otherwise_proof
                            .as_ref()
                            .and_then(|proof| checked_loop_step(proof.steps(), index, source))
                    })
                {
                    return Some(found);
                }
            }
            ProofStep::Dispatch { arms, .. } => {
                if let Some(found) = arms
                    .iter()
                    .find_map(|arm| checked_loop_step(arm.steps(), index, source))
                {
                    return Some(found);
                }
            }
            ProofStep::Match {
                arms, continuation, ..
            } => {
                for arm in arms {
                    if let Some(found) = checked_loop_step(arm.proof.steps(), index, source) {
                        return Some(found);
                    }
                }
                if let Some(found) = continuation
                    .as_ref()
                    .and_then(|proof| checked_loop_step(proof.steps(), index, source))
                {
                    return Some(found);
                }
            }
            ProofStep::CallOutcomes {
                returned_proof,
                threw_proof,
                ..
            } => {
                if let Some(found) = checked_loop_step(returned_proof.steps(), index, source)
                    .or_else(|| checked_loop_step(threw_proof.steps(), index, source))
                {
                    return Some(found);
                }
            }
            ProofStep::If {
                then_proof,
                else_proof,
                ..
            }
            | ProofStep::Branch {
                then_proof,
                else_proof,
                ..
            }
            | ProofStep::Cases {
                left_proof: then_proof,
                right_proof: else_proof,
                ..
            } => {
                if let Some(found) = checked_loop_step(then_proof.steps(), index, source)
                    .or_else(|| checked_loop_step(else_proof.steps(), index, source))
                {
                    return Some(found);
                }
            }
            ProofStep::Open { proof, .. } => {
                if let Some(found) = checked_loop_step(proof.steps(), index, source) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod loop_return_routing_tests {
    use super::*;

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/surface/proof/execution_state/loop_return_routing_tests.rs");
    }
}

#[cfg(test)]
mod exit_grouping_scaling_tests {
    include!("../../scaling_tests/surface/proof/execution_state/exit_grouping_tests.rs");
}
