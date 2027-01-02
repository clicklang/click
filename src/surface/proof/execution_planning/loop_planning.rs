use super::*;
use crate::surface::proof::smart_closures::CitedPremise;
use std::sync::Arc;

fn record_preservation_points(
    recorded_states: &mut RecordedStates,
    function_block: &FunctionBlock,
    loop_index: usize,
    body_index: usize,
    preservation: &crate::kernel::LoopPreservationContext,
) {
    let entry_state = preservation.loop_entry_state();
    let entry_selector = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Loop(loop_index),
        kind: ProgramPointKind::Entry,
    });
    // A proof step before the loop can introduce a value that the head
    // replaces. Index it while the preceding recorded state is in scope.
    recorded_states.name_recorded_proof_mints(&entry_selector, entry_state);
    let entry_scope = recorded_states.scope_names().clone();

    // Record the head first so the two entry selectors keep their names
    // for program points or memory they share with it.
    record_loop_program_state(
        recorded_states,
        function_block,
        loop_index,
        ProgramPointKind::Head,
        preservation.head_state().clone(),
    );
    record_statement_program_state(
        recorded_states,
        function_block,
        body_index,
        ProgramPointKind::Entry,
        preservation.state().clone(),
    );
    let body_scope = recorded_states.scope_names().clone();
    recorded_states.restore_scope_names(entry_scope);
    record_loop_program_state(
        recorded_states,
        function_block,
        loop_index,
        ProgramPointKind::Entry,
        entry_state.clone(),
    );
    recorded_states.restore_scope_names(body_scope);
}

/// The proof scope a loop's phase proofs are written in.
///
/// `initialize` and `maintain` bodies are written where the `loop` tactic
/// was written: inside whatever proof `match` arm, `let { ... } = unfold(...)` binding,
/// or call-result binder reached that frontier. Their sub-proofs are built
/// from fresh roots, so the scope has to be attached explicitly or a `have`
/// goal inside a phase body would fail to resolve a name the loop's own
/// clauses resolve. `ExecutionProofEnvironment::proof_locals` is the same
/// map the clause re-annotation uses.
fn phase_proof_scope(
    environment: &ExecutionProofEnvironment<'_>,
) -> PersistentBinderMap<SyntaxTerm> {
    environment
        .proof_locals
        .iter()
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect()
}

/// The first loop binder of `clause` whose name no enclosing contract binder
/// declares.
///
/// D5's landed rule is that a loop binder reuses the enclosing binder's name:
/// the loop takes over that instance, and a fresh name consumes it for the
/// rest of the function. A fresh name is therefore not in scope before the
/// loop, so an entry invariant that reads it has nothing to read and the
/// lowering fails with no name in it. This recovers the name for that
/// refusal; the loop-head checks own every other fresh-name outcome, such as
/// the ambiguity refusal for two matching instances.
fn fresh_loop_binder_name(
    function_block: &FunctionBlock,
    clause: &StructuralClause,
) -> Option<String> {
    let mut enclosing = BTreeSet::new();
    for requirement in function_block.requires() {
        if let Requirement::Resource(ResourceClause::Named { binding, .. }) = requirement {
            enclosing.insert(binding.name.clone());
        }
    }
    for ensure in function_block.ensures() {
        if let Ensure::Resource(ResourceClause::Named { binding, .. }) = ensure.ensure() {
            enclosing.insert(binding.name.clone());
        }
    }
    clause
        .resources()
        .iter()
        .find_map(|resource| match resource {
            ResourceClause::Named { binding, .. } if !enclosing.contains(&binding.name) => {
                Some(binding.name.clone())
            }
            _ => None,
        })
}

/// The written invariants of `loop_index`, read through the proof scope the
/// clause was written under: a clause bound inside a proof `match` arm names
/// that arm's bindings, and lowering sees the values they stand for.
fn loop_invariant_surfaces(
    environment: &ExecutionProofEnvironment<'_>,
    loop_index: usize,
    claim_label: &str,
) -> Result<Vec<SyntaxProposition>, ClickError> {
    environment
        .function_block
        .structural_clauses()
        .for_loop(loop_index).into_iter()
        .map(|clause| {
            clause.resolved().map_err(|message| {
                ClickError::new(format!(
                    "`{claim_label}` loop {loop_index}: could not resolve loop clause bindings: {message}"
                ))
            })
        })
        .collect::<Result<Vec<_>, _>>()
        .map(|clauses| {
            clauses
                .iter()
                .flat_map(StructuralClause::items)
                .map(|item| item.proposition().clone())
                .collect()
        })
}

/// The loop's declared `decreases` components, as the resolved clause holds
/// them. Empty when no clause declares a ranking measure or a clause's
/// bindings do not resolve; the descent member then has no written spelling.
fn loop_ranking_surfaces(
    environment: &ExecutionProofEnvironment<'_>,
    loop_index: usize,
) -> Vec<SyntaxTerm> {
    environment
        .function_block
        .structural_clauses()
        .for_loop(loop_index)
        .into_iter()
        // Keep the written proof-local names when emitting back-edge
        // proofs. Lowering resolves them in the loop's lexical scope.
        .find_map(|clause| {
            clause
                .decreases()
                .map(|measure| measure.components().to_vec())
        })
        .unwrap_or_default()
}

/// Pair the kernel's selected loop-head clauses with generated spellings that
/// explicitly read the iteration-entry state. The written, unqualified
/// clauses retain their source meaning in the enclosing presentation map.
fn record_loop_entry_invariants(
    surface_propositions: &mut SurfacePropositionMap,
    invariant_surfaces: &[SyntaxProposition],
    preservation: &crate::kernel::LoopPreservationContext,
    statement_index: usize,
) -> Result<Vec<Option<CitedPremise>>, ClickError> {
    if invariant_surfaces.len() != preservation.invariant_propositions().len() {
        return Err(ClickError::new(
            "loop-head invariant results do not align with declared clauses",
        ));
    }
    invariant_surfaces
        .iter()
        .zip(preservation.invariant_propositions())
        // A spelling that selects different propositions on different
        // paths cannot name any one of them after the join.
        .map(|(surface, kernel)| {
            let Some(kernel) = kernel else {
                return Ok(None);
            };
            let anchored = surface_at_program_point(
                surface,
                &ProgramPointRef {
                    region: CodeRegionRef::Region(statement_index),
                    kind: ProgramPointKind::Entry,
                },
            )?;
            surface_propositions.record_lowering(&anchored, kernel)?;
            Ok(Some(CitedPremise {
                kernel: kernel.clone(),
                spelling: anchored,
            }))
        })
        .collect()
}

/// Presentation for one member of the joint entry goal. Only the closer
/// visits these members. Written steps run against the whole proposition.
pub(in crate::surface::proof) struct LoopEntryMember {
    pub(in crate::surface::proof) obligation: crate::kernel::ProofObligation,
    pub(in crate::surface::proof) declaration: Option<SyntaxProposition>,
    location: String,
    written_iterator: Option<SyntaxProposition>,
}

impl LoopEntryMember {
    fn report(&self, surface: &SyntaxProposition, error: ClickError) -> ClickError {
        let owed = crate::surface::printing::source_click_proposition(surface);
        let error = if let Some(written) = &self.written_iterator {
            let written = crate::surface::printing::source_click_proposition(written);
            error.with_rewritten_place(|reason| {
                Some(format!("written invariant `{written}`: {reason}"))
            })
        } else {
            error
        };
        error.with_rewritten_place(|reason| {
            Some(format!("{} entry, owing `{owed}`: {reason}", self.location))
        })
    }
}

impl<'a> crate::surface::proof::driver::ProofDriver<'_, Proof<'a>> {
    /// Establish missing members as ordinary facts. Earlier results are
    /// available to later members. The kernel closes the original root
    /// from those facts, including on checked-only replay.
    pub(in crate::surface::proof) fn close_loop_entry(
        &self,
        members: &[LoopEntryMember],
    ) -> Result<Proof<'a>, ClickError> {
        let mut phase = self.proof.clone();
        for member in members {
            let goal = &member.obligation;
            if phase.facts().contains(goal.proposition()) {
                continue;
            }
            // A refuted path can still close the entire conjunction. Try
            // that as a candidate. On a live path
            // report why the invariant could not be read at entry.
            if goal.is_impossible_goal()
                && let Some(reason) = goal.context()
            {
                return attempt::candidate_outcome(
                    phase.driver().apply_step(ProofStep::CloseByFact),
                )?
                .ok_or_else(|| {
                    phase
                        .step_error(reason)
                        .with_proof_refusal(ProofRefusal::UnsuccessfulSearch)
                });
            }
            // Raise a generated condition only when the closer needs to
            // publish it, in the context where its `have` will be printed.
            let surface = member
                .declaration
                .clone()
                .or_else(|| phase.structural_proposition_candidate(goal.proposition()))
                .ok_or_else(|| {
                    phase.step_error(format!(
                        "could not express entry obligation for {}",
                        member.location
                    ))
                })?;
            let scope = phase.begin_have_of(
                surface.clone(),
                goal.proposition().clone(),
                goal.introductions().cloned(),
            )?;
            let checked = scope
                .body()
                .driver()
                .apply_close()
                .map_err(|error| member.report(&surface, error))?;
            phase = scope.join_with_completed_body(checked)?;
        }
        phase.driver().apply_step(ProofStep::CloseByFact)
    }
}

pub(in crate::surface::proof) fn verify_loop_initialization_pure_proof(
    mut expansion_capture: Option<&mut ExpansionCapture>,
    loop_index: usize,
    proof: &SourceProof,
    clause: &StructuralClause,
    context: &PlanningExecutionContext,
    invariant_checks: &[LoopInvariantCheck],
    environment: &ExecutionProofEnvironment<'_>,
) -> Result<CheckedLoopInitialization, ClickError> {
    let source = environment.frontier_loop_source;
    let claim_label = source.claim_label.clone();
    let initialize_site = source.proof_site.as_ref();
    let mut recorded_states = context.recorded_states.clone();
    for label in environment
        .function_block
        .structural_clauses()
        .for_loop(loop_index)
        .into_iter()
        .filter_map(StructuralClause::label)
    {
        recorded_states.label_loop(loop_index, label);
    }
    recorded_states.insert(
        ProgramPointRef {
            region: CodeRegionRef::Loop(loop_index),
            kind: ProgramPointKind::Entry,
        },
        context.state.clone(),
    );
    let invariant_items = clause.items().iter().collect::<Vec<_>>();
    let entry_goals = crate::kernel::loop_entry_goals(
        &context.state,
        invariant_checks,
        &assumptions_from_propositions(&context.pure_facts),
    )
    .map_err(|message| {
        if let Some(name) = fresh_loop_binder_name(environment.function_block, clause) {
            return ClickError::new(format!(
                "`{claim_label}`: loop binder `{name}` is not an enclosing contract binder, so an \
                 invariant that reads it has nothing to read at loop entry; reuse the enclosing \
                 binder's name, whose instance the loop takes over"
            ))
            .with_proof_refusal(ProofRefusal::Contract);
        }
        if let Some(refusal) = invariant_items.iter().find_map(|item| {
            crate::surface::diagnostics::describe_consumed_instance_field_read(
                item.proposition(),
                &context.state,
                true,
                context.recorded_states.scope_names(),
            )
        }) {
            return ClickError::new(format!(
                "`{claim_label}` loop {loop_index} invariant: {refusal}"
            ))
            .with_proof_refusal(ProofRefusal::IncompleteProof);
        }
        ClickError::new(format!("`{claim_label}`: {message}"))
    })?;
    if entry_goals.declarations().len() != invariant_items.len() {
        return Err(ClickError::new(format!(
            "loop {loop_index} entry has {} lowered declarations for {} written invariants",
            entry_goals.declarations().len(),
            invariant_items.len(),
        ))
        .with_kind(ClickErrorKind::Internal));
    }
    let phase = Proof::for_fixed_state_frontier(
        &claim_label,
        0,
        &context.pure_facts,
        environment.parameter_binding(),
        FixedStateFrame::new(
            environment.initial_state,
            &context.state,
            None,
            &recorded_states,
        ),
        &context.surface_propositions,
        environment.spec_definitions,
        environment.theorem_environment,
        &[],
    )
    .with_surface_local_scope(&phase_proof_scope(environment))
    .with_clause_scope(loop_clause_scope(environment, loop_index))
    .with_observation_environment(environment.function, environment.resource_environment)
    // The entry checks the invariants before the first pass.
    .with_loop_iterations(&crate::kernel::IntegerTerm::constant(0.into()));
    let range_iterator = environment
        .function_block
        .signature()
        .rust_loop_iterators()
        .get(loop_index)
        .and_then(Option::as_ref)
        .is_some_and(|iterator| iterator.range_bounds.is_some());
    let mut members = Vec::new();
    for (index, (item, goals)) in invariant_items
        .iter()
        .zip(entry_goals.declarations())
        .enumerate()
    {
        for goal in goals {
            members.push(LoopEntryMember {
                obligation: goal.obligation.clone(),
                declaration: goal.uses_declaration.then(|| item.proposition().clone()),
                location: format!("loop {loop_index} {}", item.title(index)),
                written_iterator: range_iterator.then(|| item.proposition().clone()),
            });
        }
    }
    let tactics = match proof.tactics() {
        Some([]) | None => &[ProofTactic::Close][..],
        Some(tactics) => tactics,
    };
    let root = phase.focus_loop_entry(&entry_goals, members)?;
    let sites = match source.initialize_source_index {
        Some(first) => {
            crate::surface::proof::pure_theorems::claim_script_sites(&root, tactics, first)
        }
        // An omitted or empty initializer belongs to the loop. Its generated
        // closer has no written occurrence or simple tactic budget of its own.
        None => vec![root.site().at_source_tactic(usize::MAX); tactics.len()],
    };
    let recorder = if let (Some(capture), Some(site), Some(start)) = (
        expansion_capture.as_deref(),
        initialize_site,
        source.initialize_source_index,
    ) {
        capture.proposition_script(site, start, tactics)
    } else {
        None
    };
    let root =
        root.with_nested_tactic_capture(recorder.as_ref().map(|record| record.nested.clone()));
    let _origin = proof
        .uses_implicit_tail()
        .then(|| crate::surface::proof_trace::TraceOrigin::enter_implicit("implicit solve"));
    let mut declined = None;
    let mut pending = None;
    let checked = root.driver().try_addressed_linear_script(
        tactics,
        &sites,
        &mut declined,
        Some(&mut pending),
        true,
    )?;
    let checked = match (checked, declined, pending) {
        (Some(done), _, _) => done,
        // A checked-only script may end with facts that close the joint
        // goal directly. Never use a declined tactic's nested goal here.
        (None, None, Some(last)) => last.driver().apply_step(ProofStep::CloseByFact)?,
        _ => {
            return Err(root
                .step_error(format!(
                    "loop {loop_index} initialization did not close its goal"
                ))
                .with_proof_refusal(ProofRefusal::IncompleteProof));
        }
    };
    if let (Some(recording), Some(site)) = (recorder, initialize_site) {
        for (index, recorder) in recording.targets {
            if let Some(result) = recorder.result() {
                let steps = result.map_err(ClickError::new)?;
                record_proof_site_tactic_expansion(
                    expansion_capture.as_deref_mut(),
                    site,
                    index,
                    &steps,
                );
            }
        }
    }
    Ok(CheckedLoopInitialization {
        certificate: checked.certificate(),
        completion: checked.completed_proposition()?,
    })
}

pub(in crate::surface::proof) struct CheckedLoopInitialization {
    pub(in crate::surface::proof) certificate: ProofCertificate,
    pub(in crate::surface::proof) completion: crate::kernel::proof::CheckedProposition,
}

/// The written candidates are the loop's own proof statements. A nested
/// loop has its own export boundary, and a have body proves its parent goal
/// in a separate scope. A statement that reads a proof name bound inside the
/// loop's proof, such as a `match` arm's field or a `obtain` witness, is
/// about a value the outer scope does not have, so it is no candidate.
fn loop_exit_claims(clause: &StructuralClause) -> Vec<&SyntaxProposition> {
    let mut claims = clause
        .ensuring
        .iter()
        .flatten()
        .filter_map(|assertion| match assertion {
            ProofAssertion::Fact(fact) => Some(fact),
            ProofAssertion::Resource(_) => None,
        })
        .collect::<Vec<_>>();
    for proof in [clause.preserve_proof(), clause.otherwise_proof()]
        .into_iter()
        .flatten()
    {
        if let Some(script) = proof.tactics() {
            collect_loop_exit_claims(script, &BTreeSet::new(), &mut claims);
        }
    }
    // Two arms may state the same export. These are declaration
    // candidates in the same enclosing scope, not evidence from either
    // arm. Keep the first occurrence and check it separately at each exit.
    let mut seen = std::collections::HashSet::new();
    claims.retain(|claim| {
        crate::instrumentation::record_deterministic_work(1);
        seen.insert(*claim)
    });
    claims
}

/// The `have` claims of `script` that read none of the names `bound` inside
/// the loop's proof, in its continuing child proofs as well.
fn collect_loop_exit_claims<'a>(
    script: &'a [ProofTactic],
    bound: &BTreeSet<&'a str>,
    claims: &mut Vec<&'a SyntaxProposition>,
) {
    use crate::surface::TacticChild;
    let mut bound = std::borrow::Cow::Borrowed(bound);
    for tactic in script {
        match tactic.written() {
            ProofTactic::Have(have) => {
                let mut read = BTreeSet::new();
                crate::surface::lowering::collect_click_proposition_referenced_names(
                    &have.proposition,
                    &mut read,
                );
                if read.iter().all(|name| !bound.contains(name.as_str())) {
                    claims.push(&have.proposition);
                }
            }
            ProofTactic::Loop(_) => {}
            ProofTactic::Match(proof_match) => {
                for arm in &proof_match.arms {
                    let mut arm_bound = bound.clone().into_owned();
                    arm_bound.extend(arm.bindings.iter().map(String::as_str));
                    collect_loop_exit_claims(&arm.tactics, &arm_bound, claims);
                }
            }
            _ => {
                for child in tactic.children() {
                    if let TacticChild::Continuing(proof) = child
                        && let Some(child_script) = proof.tactics()
                    {
                        collect_loop_exit_claims(child_script, &bound, claims);
                    }
                }
            }
        }
        let introduced = tactic.introduced_names();
        if !introduced.is_empty() {
            bound.to_mut().extend(introduced);
        }
    }
}

/// Match the proof after the loop, including the last pass's points
/// when one recorded path leaves. Record the head before the exit so
/// a name the two share stays the exit's.
fn loop_exit_recorded_states(
    loop_index: usize,
    leaving_points: Option<&RecordedRegionPoints>,
    state: &ExecutionState,
    head: &ExecutionState,
    iterations: &crate::kernel::IntegerTerm,
    context: &PlanningExecutionContext,
    environment: &ExecutionProofEnvironment<'_>,
) -> RecordedStates {
    let mut recorded_states = context.recorded_states.clone();
    record_loop_program_state(
        &mut recorded_states,
        environment.function_block,
        loop_index,
        ProgramPointKind::Head,
        head.clone(),
    );
    for (kind, state) in [
        (ProgramPointKind::Entry, &context.state),
        (ProgramPointKind::Exit, state),
    ] {
        record_code_region_program_state(
            &mut recorded_states,
            environment.function_block,
            CodeRegion::Loop(loop_index),
            kind,
            state.clone(),
        );
    }
    if let Some(points) = leaving_points {
        recorded_states.record_region_points(points);
    }
    recorded_states.record_loop_iterations(loop_index, iterations);
    recorded_states
}

/// Where a loop's clauses are written: its head, with the C names in scope
/// there, a `for` loop's own declarations among them.
fn loop_clause_scope<'a>(
    environment: &ExecutionProofEnvironment<'a>,
    loop_index: usize,
) -> ClauseScope<'a> {
    let layout = environment.source_layout;
    ClauseScope {
        function: environment.parsed_function,
        bindings: layout
            .execution_region_entry(CodeRegion::Loop(loop_index))
            .ok()
            .and_then(|head| layout.site(head))
            .and_then(|site| site.source_bindings()),
    }
}

fn loop_exit_scope<'a>(
    loop_index: usize,
    state: &'a ExecutionState,
    iterations: &crate::kernel::IntegerTerm,
    recorded_states: &'a RecordedStates,
    facts: &'a PureFactList,
    context: &'a PlanningExecutionContext,
    environment: &'a ExecutionProofEnvironment<'a>,
) -> Proof<'a> {
    Proof::for_fixed_state_frontier(
        &environment.frontier_loop_source.claim_label,
        0,
        facts,
        environment.parameter_binding(),
        FixedStateFrame::new(environment.initial_state, state, None, recorded_states),
        &context.surface_propositions,
        environment.spec_definitions,
        environment.theorem_environment,
        &[],
    )
    .with_surface_local_scope(&phase_proof_scope(environment))
    .with_clause_scope(loop_clause_scope(environment, loop_index))
    .with_observation_environment(environment.function, environment.resource_environment)
    .with_loop_iterations(iterations)
}

/// Select loop exports in the successor's scope.
/// Exit-private proof locals stay private. Only points also recorded by the
/// successor are available to name a fact from the leaving pass.
pub(super) fn scoped_loop_exit_facts(
    loop_index: usize,
    leaving_points: Option<&RecordedRegionPoints>,
    state: &ExecutionState,
    head: &ExecutionState,
    iterations: &crate::kernel::IntegerTerm,
    exits: &[(ExecutionState, crate::kernel::ExecutionFacts)],
    facts: &crate::kernel::ExecutionFacts,
    context: &PlanningExecutionContext,
    environment: &ExecutionProofEnvironment<'_>,
    check_interface: bool,
    cells_differ: bool,
) -> (Vec<bool>, Vec<Proposition>) {
    let recorded_states = loop_exit_recorded_states(
        loop_index,
        leaving_points,
        state,
        head,
        iterations,
        context,
        environment,
    );
    // The proof after the loop has the joined exit facts as well as the
    // facts from before it. A value the loop assigned, such as a pointer the
    // body retyped, is described only by those exit facts; lowering a claim
    // about it against the pre-loop facts alone refuses every path.
    let mut outer_facts = context.pure_facts.clone();
    outer_facts.extend(facts.iter().map(|fact| fact.proposition().clone()));
    let outer = loop_exit_scope(
        loop_index,
        state,
        iterations,
        &recorded_states,
        &outer_facts,
        context,
        environment,
    );
    let claims = if check_interface {
        environment
            .function_block
            .structural_clauses()
            .for_loop(loop_index)
            .map_or_else(Vec::new, |clause| {
                // An exit can disagree with the loop head about an invariant
                // that was not restated only through a cell it wrote.
                let invariants = clause
                    .items()
                    .iter()
                    .filter(|_| cells_differ)
                    .map(|item| (item.proposition(), true));
                loop_exit_claims(clause)
                    .into_iter()
                    .map(|claim| (claim, false))
                    .chain(invariants)
                    .collect()
            })
    } else {
        Vec::new()
    };
    let addresses_in_scope = |proposition: &Proposition| {
        !crate::kernel::proof::term_rewrite::proposition_pointer_terms(proposition)
            .iter()
            .any(|address| {
                matches!(address.base, AddressBase::AutomaticLocal { .. })
                    && [&context.state, state].into_iter().all(|visible| {
                        visible
                            .locals()
                            .name_for_slot(&address.with_offset(AddressOffset::constant(0)))
                            .is_none()
                    })
            })
    };
    let mut written_exports = BTreeSet::new();
    if !claims.is_empty() {
        // An exit's scope is built when a claim first reaches it: a claim
        // stops at the first exit that does not state it, so most exits'
        // scopes are never needed.
        let exit_inputs = exits
            .iter()
            .map(|_| std::cell::OnceCell::new())
            .collect::<Vec<_>>();
        let exit_scopes = exits
            .iter()
            .map(|_| std::cell::OnceCell::new())
            .collect::<Vec<_>>();
        let exit_scope = |index: usize| {
            let (state, source) = &exits[index];
            let (records, available) = exit_inputs[index].get_or_init(|| {
                // A single unchanged exit passes its exact fact stream through
                // the join. Only its program points and state are exit-local.
                let available = if source.shares_storage_with(facts) {
                    outer_facts.clone()
                } else {
                    let mut available = context.pure_facts.clone();
                    available.extend(source.iter().map(|fact| fact.proposition().clone()));
                    available
                };
                (
                    loop_exit_recorded_states(
                        loop_index,
                        leaving_points,
                        state,
                        head,
                        iterations,
                        context,
                        environment,
                    ),
                    available,
                )
            });
            exit_scopes[index].get_or_init(|| {
                loop_exit_scope(
                    loop_index,
                    state,
                    iterations,
                    records,
                    available,
                    context,
                    environment,
                )
            })
        };
        for (claim, invariant) in claims {
            // Bind lexical names once at the loop clause. A failed first
            // witness still stops the walk before opening any later exit.
            let Ok(template) = outer.bind_loop_export(claim) else {
                continue;
            };
            let instance =
                |scope: &Proof<'_>| without_open_obligation_probe(|| template.at_loop_exit(scope));
            let Ok(joined) = instance(&outer) else {
                continue;
            };
            if !addresses_in_scope(&joined) {
                continue;
            }
            // The kernel already intersected the exits. A declaration that
            // names one of those exact facts supplies an outer spelling,
            // without contributing any new evidence. A genuinely new fact
            // needs a witness from *each* exit, at its own program point.
            if facts.contains_proposition(&joined) {
                written_exports.insert(joined);
                continue;
            }
            if invariant && outer.facts().has_stated_conjunct(&joined) {
                continue;
            }
            let holds_at = |index: usize| {
                let exit = exit_scope(index);
                instance(exit).is_ok_and(|lowered| {
                    exit.facts().has_stated_conjunct(&lowered)
                        || invariant
                            && (exit.facts().pure_known_available(&lowered)
                                || exit.facts().assumptions().proves_exact(&lowered))
                })
            };
            if (0..exits.len()).all(holds_at) {
                written_exports.insert(joined);
            }
        }
    }

    visible_loop_exit_facts(facts, written_exports, &outer, addresses_in_scope)
}

/// The common facts are already checked, with the joined names substituted
/// by the kernel. Only their visibility is at issue here. A written claim
/// supplies its own witness. Otherwise require a name for every local and
/// read in the successor's scope. Keep the kernel value and its read points
/// intact, including on signed words that have several presentations.
fn visible_loop_exit_facts(
    facts: &crate::kernel::ExecutionFacts,
    mut written_exports: BTreeSet<Proposition>,
    outer: &Proof<'_>,
    addresses_in_scope: impl Fn(&Proposition) -> bool,
) -> (Vec<bool>, Vec<Proposition>) {
    // The entire intersection shares one fixed set of enclosing names
    // and recorded points. A name witnesses visibility, never truth.
    let admitted = outer
        .with_structural_raising(|site| {
            Some(
                facts
                    .iter()
                    .map(|fact| {
                        let proposition = fact.proposition();
                        written_exports.remove(proposition)
                            || (addresses_in_scope(proposition)
                                && site.proposition(proposition).is_some())
                    })
                    .collect(),
            )
        })
        .expect("a loop successor always has a fixed state");
    (admitted, written_exports.into_iter().collect())
}

pub(in crate::surface::proof) fn verify_loop_otherwise(
    mut expansion_capture: Option<&mut ExpansionCapture>,
    loop_index: usize,
    tactics: &[ProofTactic],
    loop_entry: &ExecutionState,
    exit_state: &ExecutionState,
    iterations: &crate::kernel::IntegerTerm,
    exit_facts: &crate::kernel::ExecutionFacts,
    guard_points: Option<&RecordedRegionPoints>,
    context: &PlanningExecutionContext,
    environment: &ExecutionProofEnvironment<'_>,
) -> Result<
    (
        crate::kernel::ExecutionFacts,
        ProofCertificate,
        Option<crate::surface::proof::driver::branching::GuardTransfer>,
    ),
    ClickError,
> {
    let source = environment.frontier_loop_source;
    let mut recorded_states = context.recorded_states.clone();
    record_code_region_program_state(
        &mut recorded_states,
        environment.function_block,
        CodeRegion::Loop(loop_index),
        ProgramPointKind::Entry,
        loop_entry.clone(),
    );
    recorded_states.record_loop_iterations(loop_index, iterations);
    if let Some(points) = guard_points {
        recorded_states.record_region_points(points);
    }
    let mut available = context.pure_facts.clone();
    available.extend(exit_facts.iter().map(|fact| fact.proposition().clone()));
    let phase = Proof::for_fixed_state_frontier(
        &source.claim_label,
        0,
        &available,
        environment.parameter_binding(),
        FixedStateFrame::new(
            environment.initial_state,
            exit_state,
            None,
            &recorded_states,
        ),
        &context.surface_propositions,
        environment.spec_definitions,
        environment.theorem_environment,
        &[],
    )
    .with_surface_local_scope(&phase_proof_scope(environment))
    .with_clause_scope(loop_clause_scope(environment, loop_index))
    .with_observation_environment(environment.function, environment.resource_environment)
    .with_loop_iterations(iterations)
    .with_nested_tactic_capture(
        expansion_capture
            .as_deref()
            .and_then(|capture| capture.nested_for_site(source.proof_site.as_ref())),
    );
    let entry_facts = phase.facts().clone();
    let mut restated = Vec::new();
    let (phase, transfer) = crate::surface::proof::driver::branching::interpret_guard_sequence(
        phase,
        tactics,
        source
            .otherwise_source_index
            .unwrap_or(source.loop_source_index),
        |mut phase, index, tactic| {
            phase = phase.at_source_tactic(index);
            let selected = source
                .proof_site
                .as_ref()
                .filter(|site| capture_selects_source(expansion_capture.as_deref(), site, index));
            let checkpoint = selected.map(|_| phase.checkpoint());
            phase = phase.driver().run_fixed_state_fact_step(tactic)?;
            // An explicit have may restate an entry fact absent from the loop's
            // ordinary exit facts. Preserve that written export as well.
            if matches!(tactic, ProofTactic::Have(_)) {
                restated.extend(
                    phase
                        .last_checked_facts()
                        .iter()
                        .filter(|fact| entry_facts.contains_top_level(fact))
                        .cloned(),
                );
            }
            if let Some((site, checkpoint)) = selected.zip(checkpoint) {
                record_proof_site_tactic_expansion(
                    expansion_capture.as_deref_mut(),
                    site,
                    index,
                    &phase.certificate_since(&checkpoint)?.to_proof_tactics(),
                );
            }
            Ok(phase)
        },
    )?;
    let facts = phase
        .facts()
        .introduced_since(&entry_facts)
        .ok_or_else(|| phase.step_error("loop otherwise lost its entry fact context"))?;
    Ok((
        facts
            .into_iter()
            .chain(restated)
            .map(ExecutionPureFact::new)
            .collect(),
        phase.certificate(),
        transfer,
    ))
}

/// The body the automatic closer planned for a loop with no written
/// `maintain` proof.
pub(in crate::surface::proof) struct AutomaticLoopBody {
    pub(in crate::surface::proof) certificate: ProofCertificate,
}

fn loop_preservation_frontier(
    loop_index: usize,
    loop_body_statement_index: usize,
    preservation: &crate::kernel::LoopPreservationContext,
    body: &ProgramStatement,
    update: Option<&ProgramStatement>,
    test: Option<&crate::kernel::LoopTestRegion>,
    source_layout: &SourceExecutionLayout,
) -> ExecutionFrontier {
    let continuation = crate::kernel::program_loop_continuation(update, test);
    ExecutionFrontier {
        position: FrontierPosition::StatementEntry {
            remaining: Arc::new(crate::kernel::program_loop_preservation_pass(
                body,
                update,
                test.expect("loop preservation owns its test"),
            )),
        },
        region: ExecutionRegionKind::LoopBody,
        in_loop_body: true,
        loop_phase_source: test.map(|test| crate::kernel::proof::LoopPhaseSource {
            header_index: loop_body_statement_index - 1,
            test_position: test.position,
        }),
        loop_update: continuation.as_ref().and_then(|update| {
            source_layout
                .loop_continuation_entry(loop_index)
                .map(|index| (update.clone(), index))
        }),
        natural_backedge_target: source_layout.natural_loop_target(loop_index),
        natural_exit_target: source_layout.natural_exit_target(loop_index),
        execution_start_state: Some(preservation.state().clone()),
        next_statement_index: loop_body_statement_index,
        ..ExecutionFrontier::default()
    }
}

pub(in crate::surface::proof) fn plan_automatic_loop_preservation_body(
    loop_index: usize,
    preservation: &crate::kernel::LoopPreservationContext,
    pure_facts: &PureFactList,
    enclosing_states: &RecordedStates,
    body: &ProgramStatement,
    update: Option<&Arc<ProgramStatement>>,
    test: Option<&crate::kernel::LoopTestRegion>,
    environment: &ExecutionProofEnvironment<'_>,
) -> Result<AutomaticLoopBody, ClickError> {
    let claim_label = environment.frontier_loop_source.claim_label.clone();
    let source_layout = environment.source_layout.clone();
    let loop_body_statement_index = source_layout.loop_body_entry(loop_index).ok_or_else(|| {
        ClickError::new(format!("`{claim_label}` has no source loop({loop_index})"))
    })?;
    let frontier = loop_preservation_frontier(
        loop_index,
        loop_body_statement_index,
        preservation,
        body,
        update.map(Arc::as_ref),
        test,
        &source_layout,
    );
    // A preservation proof is nested in the enclosing execution proof.
    // Its points still name fixed states; share their persistent map prefix.
    let mut recorded_states = enclosing_states.clone();
    let constants = ExecutionProofConstants {
        proof_site: environment.frontier_loop_source.proof_site.clone(),
        source_layout,
        function_entry_state: Some(environment.initial_state.clone()),
        function_source_registry: environment.function_source_registry.clone(),
        parameter_index: environment.parent_constants.parameter_index.clone(),
        parameter_naming: environment.parent_constants.parameter_naming.clone(),
        case_binders: environment.parent_constants.case_binders.clone(),
        ..ExecutionProofConstants::default()
    };
    record_preservation_points(
        &mut recorded_states,
        environment.function_block,
        loop_index,
        loop_body_statement_index,
        preservation,
    );
    let invariant_surfaces =
        loop_invariant_surfaces(environment, loop_index, claim_label.printed())?;
    let mut surface_propositions = environment.surface_propositions.clone();
    record_loop_entry_invariants(
        &mut surface_propositions,
        &invariant_surfaces,
        preservation,
        loop_body_statement_index,
    )?;
    // The planned body runs on the same head state as the checked one, so
    // it starts its identity counter where the head left it, for the same
    // reason (`verify_one_loop_preservation_proof`). Starting at the base of
    // the range gave a join in the planned body the identity the head's
    // havoc had already given a local, and the two became one value.
    let mut body_execution = ExecutionProofState::at_entry_with_descent(
        preservation.state().clone(),
        frontier,
        recorded_states,
        surface_propositions,
        PersistentSequence::default(),
        environment.function,
        environment.function_environment,
    )?;
    body_execution
        .core
        .advance_kernel_variable_mark(preservation.next_kernel_variable())
        .map_err(|message| ClickError::new(format!("`{claim_label}`: {message}")))?;
    let root = Proof::for_execution_frontier(
        &claim_label,
        0,
        body_execution,
        pure_facts.clone(),
        constants.clone(),
        environment.function_block,
        environment.function,
        environment.parsed_function,
        environment.arguments,
        environment.function_environment,
        environment.resource_environment,
        environment.spec_definitions,
        environment.theorem_environment,
    )
    .with_surface_local_scope(&phase_proof_scope(environment))
    .with_loop_iterations(preservation.iterations());
    let mut tree = IterationProof::new();
    let completed = walk_loop_body(root, &mut tree, 0)?;
    for leaf in &completed {
        let context_execution = leaf.execution_view()?.execution.clone();
        if let Some(blocker) = &context_execution.presentation.surface_record.blocker {
            return Err(ClickError::new(format!(
                "`{claim_label}` automatic preservation could not lower a body step: {blocker}"
            )));
        }
    }
    Ok(AutomaticLoopBody {
        certificate: tree.build(vec![Some(Vec::new()); completed.len()])?,
    })
}

/// Walks a loop body from `root` to its ends, one smart step at a time, as a
/// function's implicit tail walks its body: each C `if` whose condition the
/// path does not decide splits, and each arm runs on as its own path to the
/// back edge, a `break`, a `continue` or function exit, where it closes the
/// bundle with everything it established. The walk shares the implicit
/// tail's step and split budgets and its refusal past them, which names the
/// explicit join, `branch ensuring { ... }`. Returns the paths that reached
/// one of the body's ends or function exit.
pub(in crate::surface::proof) fn walk_loop_body<'a>(
    root: Proof<'a>,
    tree: &mut IterationProof,
    base: usize,
) -> Result<Vec<Proof<'a>>, ClickError> {
    let mut pending = vec![(root, tree.cursor())];
    let mut completed = Vec::new();
    let mut steps = 0usize;
    let mut splits = 0usize;
    while let Some((proof, block)) = pending.pop() {
        tree.focus(block);
        if proof.is_at_region_boundary() || proof.execution_view()?.frontier.is_at_function_exit() {
            tree.leaf(&proof, base + completed.len())?;
            completed.push(proof);
            continue;
        }
        proof.charge_execute_step(&mut steps, splits)?;
        let view = proof.execution_view()?;
        let at_branch = view
            .context
            .constants
            .source_layout
            .statement(view.frontier.next_statement_index)
            .is_some_and(|region| matches!(region.kind, SourceStatementKind::If { .. }));
        if !at_branch {
            preservation_step_paths(&proof, tree, &mut pending)?;
            continue;
        }
        // A path may already know the condition, for example from assigning
        // a comparison to a Boolean local. Retain its checked branch step.
        let error = match preservation_smart_step(&proof) {
            Ok(stepped) => {
                pending.push((stepped, tree.cursor()));
                continue;
            }
            Err(error) => error,
        };
        check_verification_deadline()?;
        // A Rust `match` arm's variant test splits into the variants the
        // facts leave live, each its own path to the back edge, as the
        // function's implicit tail splits it and as a written `match` would.
        if proof.is_at_enum_match_test()? {
            let Some(split) = error.path_case_match().cloned() else {
                return Err(error);
            };
            let split = Arc::new(split);
            let prepared = proof.prepare_execution_match(0)?;
            let plan = prepared.plan_execution_match(&split)?;
            splits += 1;
            let slots = tree.split(&prepared, IterationSplit::Match(split.clone()))?;
            for index in 0..split.arms.len() {
                let child = prepared.enter_execution_match_arm(&plan, index)?;
                tree.enter(slots, index, &child)?;
                tree.finish(&child)?;
                pending.push((child, tree.cursor()));
            }
            continue;
        }
        let FrontierPosition::StatementEntry { remaining } = &view.frontier.position else {
            return Err(
                proof.step_error("automatic preservation branch is not at a statement entry")
            );
        };
        let (source_statement, _) =
            split_next_source_operation(remaining).map_err(ClickError::new)?;
        let ProgramStatement::If { condition, .. } = source_statement else {
            return Err(proof.step_error("source branch does not match the lowered statement"));
        };
        let condition = surface_program_condition(
            &condition,
            view.state,
            Some(&view.execution.presentation.recorded_states),
        )?;
        let (split, ids) = proof.split_preservation_case(&condition, 0)?;
        splits += 1;
        let slots = tree.split(
            &proof,
            IterationSplit::Logical(ProofCaseCondition::If(condition), None),
        )?;
        for (side, id) in ids.into_iter().enumerate() {
            if let Some(id) = id {
                let child = split.focus_branch(id)?;
                tree.enter(slots, side, &child)?;
                tree.finish(&child)?;
                preservation_step_paths(&child, tree, &mut pending)?;
            }
        }
    }
    Ok(completed)
}

/// Steps the statement at the frontier. A statement whose successors are
/// path cases, such as a comparison assigned to a local, is first split on
/// the condition that separates them, as the implicit tail splits it, and each
/// case is stepped.
fn preservation_step_paths<'a>(
    proof: &Proof<'a>,
    tree: &mut IterationProof,
    pending: &mut Vec<(Proof<'a>, usize)>,
) -> Result<(), ClickError> {
    let error = match preservation_smart_step(proof) {
        Ok(stepped) => {
            pending.push((stepped, tree.cursor()));
            return Ok(());
        }
        Err(error) => error,
    };
    let Some(condition) = error.path_case_condition() else {
        return Err(error);
    };
    let (split, ids) = proof.split_preservation_case(condition, 0)?;
    let slots = tree.split(
        proof,
        IterationSplit::Logical(ProofCaseCondition::If(condition.clone()), None),
    )?;
    for (side, id) in ids.into_iter().enumerate() {
        if let Some(id) = id {
            let child = split.focus_branch(id)?;
            tree.enter(slots, side, &child)?;
            tree.finish(&child)?;
            pending.push((preservation_smart_step(&child)?, tree.cursor()));
        }
    }
    Ok(())
}

pub(in crate::surface::proof) struct LoopPreservationProofResult {
    /// The highest identity counter reached by any checked body arm.
    pub(in crate::surface::proof) next_kernel_variable: u64,
    pub(in crate::surface::proof) return_proofs: Vec<Arc<LoopReturnProof>>,
    pub(in crate::surface::proof) certificate: ProofCertificate,
    pub(in crate::surface::proof) final_exit_candidates: Vec<LoopFinalExitCandidate>,
    /// The body paths that left this loop through `break`, each an exit at
    /// its own state. The loop rule joins them with the guard-false exit.
    pub(in crate::surface::proof) early_exits: Vec<LoopEarlyExit>,
    /// The body paths that left the function through `return`, each with
    /// the value it returned and the state it returned in. The loop rule
    /// exports each as a `Return` outcome of the loop statement.
    pub(in crate::surface::proof) return_exits: Vec<LoopReturnExit>,
    /// The points each path that left the loop recorded during its pass.
    pub(in crate::surface::proof) exit_points: Vec<RecordedRegionPoints>,
    /// Loop rules checked by frontier-local tactics inside this loop's
    /// preservation proof. They are evidence for termination only; the
    /// enclosing contract still uses the outer loop's checked artifact.
    pub(in crate::surface::proof) nested_loop_rules: Vec<VerifiedLoopRule>,
    /// The loop head this preservation proof started from and the states
    /// its body reached when it returned there.
    pub(in crate::surface::proof) back_edges: crate::kernel::LoopBackEdges,
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface::proof) fn verify_one_loop_preservation_proof(
    mut expansion_capture: Option<&mut ExpansionCapture>,
    loop_index: usize,
    tactics: &[ProofTactic],
    first_generated_tactic_index: Option<usize>,
    preservation: &crate::kernel::LoopPreservationContext,
    pure_facts: &PureFactList,
    enclosing_states: &RecordedStates,
    invariant_checks: &[LoopInvariantCheck],
    ranking_measures: &[crate::kernel::RankingComponent],
    structural_measure: Option<&str>,
    condition: Option<&ProgramExpression>,
    body: &ProgramStatement,
    update: Option<&Arc<ProgramStatement>>,
    test: Option<&crate::kernel::LoopTestRegion>,
    mut guard_points: Option<&mut Vec<RecordedRegionPoints>>,
    environment: &ExecutionProofEnvironment<'_>,
) -> Result<LoopPreservationProofResult, ClickError> {
    // A `cases` that rejoins its arms is noted for the rest of this proof's
    // check, so a back edge that then fails to close says the rejoin dropped
    // what only one arm established.
    let _cases_note = crate::surface::proof::begin_preservation_cases_note();
    let source = environment.frontier_loop_source;
    let claim_label = source.claim_label.clone();
    let preserve_source_index = source
        .preserve_source_index
        .unwrap_or(source.loop_source_index);
    let preserve_site = source.proof_site.as_ref();

    // A trailing shared closer can run the implicit tail before closing the
    // bundle. Capture the whole phase so the checked tail and each leaf's
    // closer stay where their premises and memory states were established.
    let capture_shared_closer = tactics.last().is_some_and(|tactic| {
        matches!(
            tactic,
            ProofTactic::Close
                | ProofTactic::Solve
                | ProofTactic::CloseInvariants
                | ProofTactic::CloseInvariantsBy(_)
        )
    }) && expansion_capture.as_deref().is_some_and(|capture| {
        let index = preserve_source_index + source_tactic_count(&tactics[..tactics.len() - 1]);
        preserve_site.is_some_and(|site| capture.selects(site, index))
            && capture
                .batch
                .as_ref()
                .and_then(|batch| batch.targets.get(&index))
                .unwrap_or(capture)
                .nested
                .is_none()
    });

    let mut program = if source.preserve_source_index.is_none() {
        build_generated_certificate_proof(tactics, claim_label.as_str(), preserve_source_index)?
    } else {
        build_internal_proof_from_source_index(tactics, preserve_source_index)?
    };
    if let Some(first_generated_tactic_index) = first_generated_tactic_index {
        // Automatic preservation appends planned body steps
        // after the source-written unfold prefix. They are owned by the loop
        // tactic, not additional source occurrences after `maintain`.
        // Detach them so a later nested clause cannot be mistaken for one of
        // these generated tactics by expand.
        detach_generated_suffix_from_source_indices(&mut program, first_generated_tactic_index);
    }
    let source_layout = environment.source_layout.clone();
    let loop_body_statement_index = source_layout.loop_body_entry(loop_index).ok_or_else(|| {
        ClickError::new(format!("`{claim_label}` has no source loop({loop_index})"))
    })?;
    let invariant_surfaces =
        loop_invariant_surfaces(environment, loop_index, claim_label.printed())?;
    // The generated maintenance proof is written in the original loop
    // scope. Keep names introduced by obtain instead of printing the
    // resolved witness as an anonymous kernel value.
    let declared_invariant_surfaces: Vec<_> = environment
        .function_block
        .structural_clauses()
        .for_loop(loop_index)
        .into_iter()
        .flat_map(StructuralClause::items)
        .map(|item| item.proposition().clone())
        .collect();
    let frontier = loop_preservation_frontier(
        loop_index,
        loop_body_statement_index,
        preservation,
        body,
        update.map(Arc::as_ref),
        test,
        &source_layout,
    );
    // Inner points remain local to this proof's persistent-map version.
    let mut recorded_states = enclosing_states.clone();
    let nested_tactic_capture = expansion_capture
        .as_deref()
        .and_then(|capture| capture.nested_for_site(preserve_site));
    let mut constants = ExecutionProofConstants {
        nested_tactic_capture,
        proof_site: preserve_site.cloned(),
        invariant_body_context: Some(Arc::new(InvariantBodyContext {
            loop_index,
            loop_entry_state: preservation.loop_entry_state().clone(),
            loop_entry_selector: Some(ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Loop(loop_index),
                kind: ProgramPointKind::Entry,
            })),
            iteration_entry_state: preservation.state().clone(),
            iteration_entry_selector: Some(ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Region(loop_body_statement_index),
                kind: ProgramPointKind::Entry,
            })),
            iterations: Some(preservation.iterations().clone()),
            checks: invariant_checks.to_vec(),
            entry_guard: condition.cloned().map(Arc::new),
            ranking_measures: ranking_measures.to_vec(),
            ranking_surfaces: loop_ranking_surfaces(environment, loop_index),
            structural_measure: structural_measure.map(str::to_string),
            // Generated back-edge proofs use the invariant's written
            // bindings from the loop's lexical scope.
            declared_invariant_surfaces: declared_invariant_surfaces.clone(),
            written_forms: Arc::default(),
            loop_head_premises: Vec::new(),
            binders: preservation.binders().to_vec(),
            binder_names: Arc::new({
                // The head's pass count is spelled `iterations`.
                let mut names = written_invariant_binder_names(invariant_checks);
                if let crate::kernel::IntegerTerm::Variable(count) = preservation.iterations() {
                    names.insert(
                        *count,
                        SurfaceBinder::from(crate::surface::LOOP_ITERATIONS_NAME),
                    );
                }
                names
            }),
        })),
        source_layout,
        function_entry_state: Some(environment.initial_state.clone()),
        function_source_registry: environment.function_source_registry.clone(),
        parameter_index: environment.parent_constants.parameter_index.clone(),
        parameter_naming: environment.parent_constants.parameter_naming.clone(),
        case_binders: environment.parent_constants.case_binders.clone(),
        ..ExecutionProofConstants::default()
    };
    let mut surface_propositions = environment.surface_propositions.clone();
    record_preservation_points(
        &mut recorded_states,
        environment.function_block,
        loop_index,
        loop_body_statement_index,
        preservation,
    );
    // The invariants are available at the body entry as kernel facts. A
    // pre-tested loop also has its condition there; a do-while does not, so
    // it must not be recorded as an available premise for the first body.
    let loop_condition = condition
        .map(|condition| {
            surface_program_condition(condition, preservation.state(), Some(&recorded_states))
        })
        .transpose()?;
    // The loop head's own clauses, in declaration order, are what a smart
    // bundle closure may cite for a ranking member. Each declared invariant
    // is named twice, once as written and once re-read at iteration entry:
    // the back edge holds the written spelling only where an earlier bundle
    // member or an inner loop already established it, and the closer keeps
    // only the spellings that are exactly available there. Nothing else
    // becomes a candidate, so the set is named by the loop head rather than
    // selected from the ambient fact context.
    let mut loop_head_premises = invariant_surfaces
        .iter()
        .map(|surface| (*surface).clone())
        .collect::<Vec<_>>();
    let entry_invariants = record_loop_entry_invariants(
        &mut surface_propositions,
        &invariant_surfaces,
        preservation,
        loop_body_statement_index,
    )?;
    loop_head_premises.extend(
        entry_invariants
            .iter()
            .flatten()
            .map(|fact| fact.spelling.clone()),
    );
    if let Some(loop_condition) = loop_condition
        && let Ok(lowered) = lower_fixed_state_proposition(
            &loop_condition,
            pure_facts,
            environment.parameter_binding(),
            FixedStateFrame::new(
                environment.initial_state,
                preservation.state(),
                None,
                &recorded_states,
            ),
            environment.spec_definitions,
        )
    {
        let surface = surface_at_program_point(
            &loop_condition,
            &ProgramPointRef {
                region: CodeRegionRef::Region(loop_body_statement_index),
                kind: ProgramPointKind::Entry,
            },
        )?;
        surface_propositions.record_lowering(&surface, &lowered)?;
        loop_head_premises.push(surface);
    }
    if let Some(bundle) = constants.invariant_body_context.as_mut() {
        Arc::make_mut(bundle).loop_head_premises = loop_head_premises;
    }
    let proof_site_for_driver = constants.proof_site.clone();
    let owning_source_index = if environment
        .frontier_loop_source
        .preserve_source_index
        .is_none()
    {
        preserve_source_index
    } else {
        usize::MAX
    };
    // The body runs on a head state that already carries the identities the
    // head invented: the havoc of every local and mutable cell the body
    // writes, a re-bound binder's model fields, an arbitrary algebraic
    // binding. Starting this proof's counter at the base of the identity
    // range would hand the body's first heap allocation, opaque call result
    // or nested join one of them.
    let mut body_execution = ExecutionProofState::at_entry_with_descent(
        preservation.state().clone(),
        frontier,
        recorded_states,
        surface_propositions,
        PersistentSequence::default(),
        environment.function,
        environment.function_environment,
    )?;
    body_execution
        .core
        .advance_kernel_variable_mark(preservation.next_kernel_variable())
        .map_err(|message| ClickError::new(format!("`{claim_label}`.maintain: {message}")))?;
    let root = Proof::for_execution_frontier(
        &claim_label,
        internal_proof_first_index(&program).unwrap_or(0),
        body_execution,
        pure_facts.clone(),
        constants.clone(),
        environment.function_block,
        environment.function,
        environment.parsed_function,
        environment.arguments,
        environment.function_environment,
        environment.resource_environment,
        environment.spec_definitions,
        environment.theorem_environment,
    )
    .with_surface_local_scope(&phase_proof_scope(environment))
    .with_loop_iterations(preservation.iterations());
    if let Some(parent_lineage) = crate::surface::proof_trace::loop_parent_lineage() {
        root.register_trace_scope_under(parent_lineage);
    }
    let mut leaves = Vec::new();
    let mut tree = IterationProof::new();
    let mut unfinished = Vec::new();
    advance_preservation_region(
        root,
        &program,
        &mut crate::surface::proof::driver::branching::LiveArm::iteration(None, None),
        expansion_capture.as_deref_mut(),
        proof_site_for_driver.as_ref(),
        owning_source_index,
        &claim_label,
        &mut leaves,
        &mut tree,
        &mut unfinished,
        None,
    )?;
    // A way out hands the body's resources back to the enclosing branch.
    let exit_refusal = |error| {
        ClickError::new(format!(
            "`{claim_label}` (loop {loop_index}): what the loop leaves cannot be returned to the resources held outside it: {}",
            describe_resource_context_validity_error(error, environment.parameter_binding())
        ))
        .with_proof_refusal(ProofRefusal::IncompleteProof)
    };
    let mut closers = vec![None; leaves.len()];
    let mut final_exit_candidates = Vec::new();
    let mut early_exits = Vec::new();
    // One entry for each way out of the loop. A path that leaves by a `break`
    // or a test inside its pass holds the points it recorded, from the start
    // of the pass on: after the loop they name that pass's points. A way out
    // that keeps no points, such as a false guard at the head, still counts.
    let pass_start = enclosing_states.history_mark();
    let mut exit_points = Vec::new();
    let mut return_exits = Vec::new();
    let mut return_proofs = Vec::new();
    let mut seen_nested_returns = std::collections::HashSet::new();
    // Each exit is recorded once. The lists are compared by a hash of the
    // exit's state and facts first, so a new exit is checked for equality only against
    // exits in its own bucket rather than against every exit recorded so far.
    let mut seen_final_exits = SeenLoopExits::default();
    let mut seen_early_exits = SeenLoopExits::default();
    let mut back_edge_states = Vec::new();
    let mut exits_at_head = false;
    let mut next_kernel_variable = preservation.next_kernel_variable();

    let mut nested_loop_rules = Vec::new();

    // A path whose script ran out of tactics is reported only after the
    // finished paths have closed their back edges below, so a wrong
    // `close_invariants` on a finished arm is named while its sibling arm
    // is still being written. The report is prepared first because the
    // loop consumes the leaves it counts.
    if crate::surface::proof_trace::enabled_for(&claim_label) {
        for (path_index, path) in unfinished.iter().enumerate() {
            path.proof.record_unfinished_trace(&claim_label, path_index);
        }
    }
    let deferred_frontier = unfinished
        .first()
        .map(|path| path.report(claim_label.printed(), &leaves));
    let mut selected_guards = BTreeMap::new();
    for (leaf_index, leaf) in leaves.into_iter().enumerate() {
        let before_restore = leaf.path_step_count()?;
        let leaf = leaf.restore_maintenance_scopes()?;
        leaf.record_nested_accepted_trace(&claim_label, leaf_index);
        let context_execution = leaf.execution_view()?.execution.clone();
        for rule in context_execution.core.frontier_loop_rules.iter() {
            if !nested_loop_rules
                .iter()
                .any(|existing: &VerifiedLoopRule| existing == rule)
            {
                nested_loop_rules.push(rule.clone());
            }
        }
        let context_frontier = leaf.execution_view()?.frontier.clone();
        for case in &context_execution.presentation.case_assumptions {
            if let Some(index) = case.loop_guard
                && let Some(site) = proof_site_for_driver.as_ref()
                && capture_selects_source(expansion_capture.as_deref(), site, case.tactic_index)
            {
                selected_guards.insert(case.tactic_index, index);
            }
        }

        let mut tail = leaf.path_suffix(before_restore)?;
        // Automatically planned splits already give each path its own
        // execution tail. Request the ordinary closer on each back edge.
        let region_solve = context_execution
            .presentation
            .region_solve
            .or_else(|| first_generated_tactic_index.map(|_| (tactics.len(), usize::MAX)));
        let proof_site = leaf.execution_view()?.context.constants.proof_site.clone();
        let invariants_close_requested = context_execution.core.region_invariants_close_requested;
        // A path that left through `break` is an exit, not a back edge: it
        // owes no invariant and no measure, and the loop rule joins it with
        // the loop's other exits instead of returning it to the head.
        let is_early_exit = context_frontier.loop_control.is_exit();
        // A path that reached the function exit left through `return`. It is
        // a function-exit path of the enclosing execution in every loop form,
        // and owes neither an invariant nor a measure.
        let is_return_exit = context_frontier.is_at_function_exit();
        let jump_target = match context_frontier.loop_control {
            crate::kernel::proof::LoopControlExit::Jump(target) => Some(target),
            _ => None,
        };
        let is_terminal_return_exit = is_return_exit || jump_target.is_some();
        let has_retained_invariant_body = context_execution
            .core
            .checked_invariant_lowerings()
            .is_some();
        let statement_index = context_frontier.next_statement_index;
        let (closer_index, closer_source, closer_name, closer_class) =
            if let Some(step) = context_execution.presentation.invariant_closer_step {
                (
                    step.tactic_index,
                    step.source_index,
                    "close_invariants",
                    "simple",
                )
            } else if let Some((tactic_index, source_index)) = region_solve {
                (tactic_index, source_index, "solve", "smart")
            } else {
                // The implicit bundle closer plans a default `close()` body.
                // Its premise selection is smart work even when the first
                // checked member happens to close by `close()`.
                let (at, name) = match source.preserve_source_index {
                    Some(at) => (at, crate::instrumentation::IMPLICIT_LOOP_CLOSER_TACTIC),
                    None => (
                        source.loop_source_index,
                        crate::instrumentation::IMPLICIT_SOLVE_TACTIC,
                    ),
                };
                (tactics.len(), at, name, "smart")
            };
        let _timing = crate::instrumentation::enabled().then(|| {
            if crate::instrumentation::starts_enabled() {
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(
                        crate::instrumentation::TacticEvent {
                            source_tactic_path: None,
                            claim: claim_label.as_str().to_string(),
                            tactic_index: closer_index,
                            tactic_name: closer_name.to_string(),
                            class: closer_class.to_string(),
                            statement_index,
                            source_index: closer_source,
                        },
                    ),
                );
            }
            let timing_context = TimingTacticContext {
                source_tactic_path: None,
                claim_label: claim_label.as_str().to_string(),
                tactic_index: closer_index,
                source_index: closer_source,
                tactic_name: closer_name.to_string(),
                tactic_class: closer_class.to_string(),
                statement_index,
            };
            push_timing_tactic(timing_context.clone());
            TacticTiming {
                source_tactic_path: None,
                claim_label: claim_label.as_str().to_string(),
                tactic_index: closer_index,
                source_index: closer_source,
                tactic_name: closer_name.to_string(),
                tactic_class: closer_class,
                statement_index,
                start: std::time::Instant::now(),
                context: timing_context,
            }
        });
        let bundle_checkpoint = leaf.checkpoint();
        // A region-level `close()` is a Surface planner. Establish each named
        // invariant through the checked proposition Proof before asking the
        // kernel to close the bundle. In particular, upper-bound extension
        // now becomes a nested proof `if` here instead of recursive search in
        // proposition reasoning.
        let mut leaf = leaf;
        if is_terminal_return_exit || is_early_exit {
            // Nothing is closed on an exit path, so nothing is planned here.
        } else if !has_retained_invariant_body && region_solve.is_some() {
            if declared_invariant_surfaces.len() != invariant_checks.len()
                || entry_invariants.len() != invariant_checks.len()
            {
                return Err(leaf.step_error(
                    "surface invariants do not align with the lowered invariant bundle",
                ));
            }
            let mut introduced = Vec::new();
            for (index, invariant) in declared_invariant_surfaces.iter().enumerate() {
                // Keep declaration positions when a path-dependent member
                // has no common entry fact. It cannot move a later one up.
                if let Some(entry) = &entry_invariants[index] {
                    introduced.push(entry.clone());
                }
                let scope = leaf.driver().open_have(invariant.clone())?;
                let Some(proved) = (scope).driver().try_solve_closure_with_facts(&introduced)?
                else {
                    continue;
                };
                leaf = proved.join()?;
            }
        }
        let (checked, boundary) = if is_terminal_return_exit || is_early_exit {
            (leaf.clone(), None)
        } else if invariant_checks.is_empty()
            && ranking_measures.is_empty()
            && structural_measure.is_none()
        {
            let boundary = leaf
                .check_loop_boundary(
                    preservation.loop_entry_state(),
                    preservation.state(),
                    preservation.iterations(),
                    condition,
                    &[],
                    preservation.binders(),
                    structural_measure,
                    environment.function.composite_resource_definitions(),
                    false,
                )
                .map_err(|error| {
                    error.with_context(format!("`{claim_label}` (loop {loop_index} state join)"))
                })?;
            (leaf.clone(), Some(boundary))
        } else {
            leaf.driver()
                .prepare_loop_invariant_bundle(
                    preservation.loop_entry_state(),
                    preservation.state(),
                    preservation.iterations(),
                    condition,
                    invariant_checks,
                    ranking_measures,
                    structural_measure,
                    &invariant_surfaces,
                    preservation.binders(),
                    environment.function.composite_resource_definitions(),
                )
                .and_then(|(proof, boundary)| {
                    proof
                        .certify_loop_invariant_bundle(
                            invariant_checks,
                            boundary.required_ranking_measures(ranking_measures),
                        )
                        .map(|proof| (proof, Some(boundary)))
                })
                .map_err(|error| {
                    let error = error.with_context(format!(
                        "`{claim_label}` (loop {loop_index} invariant bundle preservation)"
                    ));
                    // A closer the `loop` tactic generated is no written tactic;
                    // the `loop` tactic is where the user reads its failure.
                    error.attributed_to_source_tactic(
                        environment.frontier_loop_source.loop_source_index,
                    )
                })?
        };
        // An iteration that returns to the head, or leaves through the head's
        // own exit, is on no exit's path: the loop rule reads its writes from
        // this state.
        if let Some(boundary) = &boundary
            && (boundary.back_edge_state().is_some() || boundary.exits_at_head())
        {
            if let Some(reason) = preservation.unabstracted_write(
                environment.function.contract_interface(),
                boundary.state(),
                environment.function.composite_resource_definitions(),
                boundary.prepared_edge().assumptions(),
            ) {
                return Err(checked.step_error(reason));
            }
            back_edge_states.push(boundary.state().clone());
        }
        exits_at_head |= boundary.as_ref().is_some_and(LoopBoundary::exits_at_head);
        let checked_execution = checked.execution_view()?.execution.clone();
        next_kernel_variable =
            next_kernel_variable.max(checked_execution.core.kernel_variable_mark());
        // An inner loop may return while this iteration continues. Export
        // those checked terminal paths through the outer rule as well.
        for pending in checked_execution.core.pending_loop_returns() {
            let crate::kernel::proof::ExitOwner::Loop {
                loop_index: inner_loop,
                return_index,
            } = pending.owner
            else {
                return Err(ClickError::new("an iteration must own its returned paths"));
            };
            let Some(nested) = inner_loop
                .and_then(|index| {
                    checked_execution
                        .presentation
                        .loop_return_proofs
                        .get(&index)
                })
                .and_then(|proofs| proofs.paths.get(return_index))
            else {
                return Err(ClickError::new("nested loop return lost its surface owner"));
            };
            if !seen_nested_returns.insert(Arc::as_ptr(nested) as usize) {
                continue;
            }
            let (value, state) = pending
                .loop_exit()
                .ok_or_else(|| ClickError::new("nested loop exit has no outcome value"))?;
            return_exits.push(
                LoopReturnExit::from_store(value, state.clone(), &pending.pure_facts)
                    .with_borrow_evidence(pending.borrow_evidence.clone()),
            );
            let mut nested = (**nested).clone();
            nested.owners.push((
                loop_index,
                environment.frontier_loop_source.loop_source_index,
            ));
            return_proofs.push(Arc::new(nested));
        }
        if is_return_exit {
            // The path left the function here. The loop rule exports it as a
            // `Return` outcome of the loop statement, so the enclosing
            // execution certifies the postcondition and the resource
            // obligations on the returned value and the state at the
            // `return`. It is neither a back edge nor a candidate for the
            // loop guard's next evaluation: offered as a candidate, a guard
            // the C never falsifies (a natural cycle's `while (1)`) swallowed
            // it, and dropped outright it never reached certification.
            let (value, state) = checked_execution
                .core
                .completed_return_outcome()
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "`{claim_label}` (loop {loop_index} preservation): a path that reached the function exit retained no returned outcome"
                    ))
                })?;
            let (state, exit_facts) = preservation
                .restored_return(
                    &state,
                    checked.facts(),
                    &assumptions_from_propositions(checked.facts()),
                )
                .map_err(exit_refusal)?;
            let exit = LoopReturnExit::from_store(value, state, &exit_facts)
                .with_borrow_evidence(checked_execution.core.borrow_evidence().clone());
            // Equal semantic exits may carry different written proofs. Keep
            // each arm so no source proof disappears through deduplication.
            return_exits.push(exit);
            if let Some(nested) = context_execution.loop_return_proof(0) {
                let mut nested = (**nested).clone();
                nested.owners.push((
                    loop_index,
                    environment.frontier_loop_source.loop_source_index,
                ));
                return_proofs.push(Arc::new(nested));
            } else {
                let mut tactics = context_execution
                    .presentation
                    .post_execution_tactics
                    .clone();
                if tactics.is_empty() {
                    tactics.push(DeferredPostExecutionTactic {
                        lexical_bindings: None,
                        reads_deferred_binding: false,
                        tactic_index: environment.frontier_loop_source.loop_tactic_index,
                        source_index: environment.frontier_loop_source.loop_source_index,
                        tactic: PostExecutionTactic::Solve,
                    });
                }
                return_proofs.push(Arc::new(LoopReturnProof {
                    otherwise: None,
                    loop_index,
                    source_occurrence: Some(environment.frontier_loop_source.loop_source_index),
                    owners: {
                        let mut owners = PersistentSequence::default();
                        owners.push((
                            loop_index,
                            environment.frontier_loop_source.loop_source_index,
                        ));
                        owners
                    },
                    arm_route: tree.return_route(leaf_index),
                    tactics,
                    batch_captures: context_execution
                        .presentation
                        .expansion
                        .batch_deferred_captures
                        .clone(),
                    capture: context_execution
                        .presentation
                        .expansion
                        .deferred_tactic_capture
                        .clone(),
                }));
            }
        } else if let Some(target) = jump_target {
            // The jump leaves for its named label without owing the loop
            // invariant or ranking bundle.
            let (state, exit_facts) = preservation
                .restored_exit(
                    &checked_execution.core.state,
                    checked.facts(),
                    &assumptions_from_propositions(checked.facts()),
                )
                .map_err(exit_refusal)?;
            let exit = LoopFinalExitCandidate::from_store(state, &exit_facts)
                .with_jump_target(target)
                .with_borrow_evidence(checked_execution.core.borrow_evidence().clone());
            if seen_final_exits.is_new(
                exit.state(),
                exit.pure_facts(),
                &final_exit_candidates,
                &exit,
            ) {
                final_exit_candidates.push(exit);
            }
            exit_points.push(RecordedRegionPoints::default());
        } else if is_early_exit {
            let points = context_execution
                .presentation
                .recorded_states
                .recorded_since(&pass_start);
            let guard_false = matches!(
                context_frontier.loop_control,
                crate::kernel::proof::LoopControlExit::TestFalse
            );
            let points_index = if guard_false {
                guard_points.as_deref_mut().map(|records| {
                    let index = records.len();
                    records.push(points.clone());
                    index
                })
            } else {
                None
            };
            exit_points.push(points);
            // The exit is this path's own state and the facts it retained
            // there. The loop rule joins it with every other exit into the
            // single successor, so nothing about this path is dropped and
            // nothing about it is assumed to satisfy the invariants.
            let state = preservation
                .restored_exit_state(
                    &checked_execution.core.state,
                    &assumptions_from_propositions(checked.facts()),
                )
                .map_err(exit_refusal)?;
            let exit = LoopEarlyExit::from_store(state, checked.facts())
                .with_guard_false(guard_false)
                .with_guard_points_index(points_index)
                .with_borrow_evidence(checked_execution.core.borrow_evidence().clone());
            if seen_early_exits.is_new(exit.state(), exit.pure_facts(), &early_exits, &exit) {
                early_exits.push(exit);
            }
        } else if let Some(exit_state) = boundary
            .as_ref()
            .and_then(LoopBoundary::explicit_exit_state)
        {
            // This classified false-guard exit needs its own state; a
            // head-compatible exit already has the invariant-head summary.
            // A feasible continuing edge with different ownership was refused
            // by the producer rather than reinterpreted as an exit.
            let join_assumptions = checked.back_edge_assumptions(&checked_execution);
            let (state, exit_facts) = preservation
                .restored_exit(exit_state, checked.facts(), &join_assumptions)
                .map_err(exit_refusal)?;
            let points_index = guard_points.as_deref_mut().map(|records| {
                let index = records.len();
                records.push(
                    context_execution
                        .presentation
                        .recorded_states
                        .recorded_since(&pass_start),
                );
                index
            });
            let candidate = LoopFinalExitCandidate::from_store(state, &exit_facts)
                .with_guard_points_index(points_index)
                .with_borrow_evidence(checked_execution.core.borrow_evidence().clone());
            if seen_final_exits.is_new(
                candidate.state(),
                candidate.pure_facts(),
                &final_exit_candidates,
                &candidate,
            ) {
                final_exit_candidates.push(candidate);
            }
            exit_points.push(RecordedRegionPoints::default());
        }
        let closer_tactics = if is_terminal_return_exit
            || is_early_exit
            || (invariant_checks.is_empty()
                && ranking_measures.is_empty()
                && structural_measure.is_none())
            || invariants_close_requested
        {
            Vec::new()
        } else {
            checked
                .certificate_since(&bundle_checkpoint)?
                .to_proof_tactics()
                .to_vec()
        };
        if closer_name == crate::instrumentation::IMPLICIT_LOOP_CLOSER_TACTIC
            && !closer_tactics.is_empty()
            && crate::instrumentation::enabled()
        {
            crate::instrumentation::emit(
                crate::instrumentation::VerificationEvent::LoopCloserProof,
            );
        }
        let omitted_frontier_preservation = environment
            .frontier_loop_source
            .preserve_source_index
            .is_none();
        if !capture_shared_closer
            && !omitted_frontier_preservation
            && region_solve.is_some_and(|(_, source_index)| {
                // Region solve is deferred by the preservation driver, so it
                // never opens an active tactic capture. Match its selected
                // source occurrence just as the driver's explicit steps do.
                proof_site.as_ref().is_some_and(|site| {
                    capture_selects_source(expansion_capture.as_deref(), site, source_index)
                })
            })
        {
            let capture = ProofCertificateBuilder {
                steps: ProofCertificate::from_proof_tactics(&closer_tactics)
                    .expect("the loop closer is a simple proof")
                    .steps()
                    .to_vec(),
                ..ProofCertificateBuilder::default()
            };
            // A region whose invariants are already closed has a
            // legitimately empty closer: the selected `close()` contributes no
            // surface tactics and its exact expansion removes it.
            if let Some(selected) = region_solve.map(|(_, source)| source)
                && let Some(outer) = expansion_capture.as_deref_mut()
                && let Some(batch) = &mut outer.batch
            {
                batch.active_source = Some(selected);
            }
            finish_tactic_expansion_capture(
                expansion_capture.as_deref_mut(),
                &capture,
                closer_tactics.is_empty(),
            );
        }
        tail.extend(
            ProofCertificate::from_proof_tactics(&closer_tactics)
                .expect("the loop closer is a simple proof")
                .into_steps(),
        );
        closers[leaf_index] = Some(tail);
    }
    if let Some(frontier) = deferred_frontier {
        return Err(frontier);
    }
    if exits_at_head {
        exit_points.push(RecordedRegionPoints::default());
    }
    let certificate = tree.build(closers)?;
    if let Some(site) = proof_site_for_driver.as_ref() {
        for (source, index) in selected_guards {
            let step = checked_loop_step(certificate.steps(), index, Some(source))
                .ok_or_else(|| ClickError::new("selected nested guard expansion lost its loop"))?;
            record_proof_site_tactic_expansion(
                expansion_capture.as_deref_mut(),
                site,
                source,
                &[step.to_proof_tactic()],
            );
        }
    }
    if capture_shared_closer {
        let capture = expansion_capture.expect("selected shared closer");
        let selected = preserve_source_index + source_tactic_count(&tactics[..tactics.len() - 1]);
        if capture.batch.is_some() {
            let target = capture
                .target_mut(selected)
                .expect("selected shared closer");
            target.active = true;
            target.result = Some(Ok(certificate.to_proof_tactics()));
            target.replaces_from = Some(preserve_source_index);
        } else {
            capture.active = true;
            capture.result = Some(Ok(certificate.to_proof_tactics()));
            crate::surface::expansion::note_expansion_replaces_from(preserve_source_index);
        }
    }
    Ok(LoopPreservationProofResult {
        next_kernel_variable,
        return_proofs,
        certificate,
        final_exit_candidates,
        early_exits,
        return_exits,
        nested_loop_rules,
        exit_points,
        back_edges: preservation.back_edges(back_edge_states, exits_at_head),
    })
}

/// The exits already recorded in one list, by the hash of each exit's state
/// and facts.
///
/// `Vec::contains` compared a new exit with every earlier one, and two exits
/// of one loop body usually agree on most of their state, so each comparison
/// read most of a state before finding the difference. The answer here is the
/// same: an exit is new exactly when no recorded exit equals it. Only the
/// candidates for that equality are narrowed.
#[derive(Default)]
struct SeenLoopExits {
    by_hash: std::collections::HashMap<u64, Vec<usize>>,
}

impl SeenLoopExits {
    /// Whether `exit` equals none of `recorded`, and files it at the position
    /// the caller is about to push it to when it is new.
    fn is_new<T: PartialEq>(
        &mut self,
        state: &ExecutionState,
        facts: &crate::kernel::LoopExitFacts,
        recorded: &[T],
        exit: &T,
    ) -> bool {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        state.hash(&mut hasher);
        for fact in facts.iter() {
            fact.hash(&mut hasher);
            crate::instrumentation::record_deterministic_work(1);
        }
        crate::instrumentation::record_deterministic_work(1);
        let bucket = self.by_hash.entry(hasher.finish()).or_default();
        if bucket.iter().any(|index| {
            crate::instrumentation::record_deterministic_work(1);
            &recorded[*index] == exit
        }) {
            return false;
        }
        bucket.push(recorded.len());
        true
    }
}

#[cfg(test)]
mod loop_exit_claim_tests {
    use super::*;

    /// A `have` that reads a `match` arm's field names a value the scope
    /// after the loop does not have, so it is no export candidate; one that
    /// reads only outer names is.
    #[test]
    fn a_claim_reading_a_match_binding_is_no_loop_export_candidate() {
        let c = "void count_down_model(int *p, int n) {\n    while (n > 0)\n        n--;\n}\n";
        let click = r#"
            verifying "exports.c";
            spec enum Model { Empty, Item(int32) }
            resource cell(p: int32*) {
                field model: Model;
                owns p[0..1];
            }
            void count_down_model(int32* p, int32 n) {
                owns c: cell(p);
                requires n >= 0;
                ensures true;
            } by {
                loop {
                    invariant n >= 0;
                    decreases n;
                    otherwise {
                        match old(c.model) {
                            Model::Empty => { have n == n; }
                            Model::Item(value) => {
                                have value == value;
                                have n == n;
                                have n >= 0;
                            }
                        }
                    }
                }
            }
        "#;
        let parsed = crate::surface::verification::parse_click_file_with_c_sources(
            click,
            &[("exports.c", c)],
        )
        .unwrap_or_else(|error| panic!("{}", error.message()));
        let block = &parsed.function_blocks()[0];
        let clause = block
            .grouped_proof()
            .and_then(SourceProof::tactics)
            .into_iter()
            .flatten()
            .find_map(|tactic| match tactic {
                ProofTactic::Loop(clause) => Some(clause),
                _ => None,
            })
            .expect("the proof has its loop");
        let claims = loop_exit_claims(clause)
            .into_iter()
            .map(crate::surface::printing::source_click_proposition)
            .collect::<Vec<_>>();
        assert_eq!(claims, ["n == n", "n >= 0"]);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/execution_planning/loop_planning.rs");
}
