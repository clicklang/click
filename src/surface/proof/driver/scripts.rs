//! Proof script orchestration; explicit operations remain on Proof.
use super::*;
use crate::surface::proof::driver::ProofDriver;
use crate::surface::proof::driver::branching::{
    ArmResult, Departures, LiveArm, ScriptStep, interpret_arms, interpret_script,
};
use crate::surface::proof::smart_closures::CitedPremise;

use crate::kernel::proof::{
    PropositionIdentityKey, proposition_identity_key, proposition_with_canonical_binders,
    propositions_are_alpha_equal,
};
use std::collections::VecDeque;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum ConjunctKey {
    Indexed(PropositionIdentityKey),
    Structural(Box<Proposition>),
}

impl ConjunctKey {
    fn of(proposition: &Proposition) -> Self {
        match proposition_identity_key(proposition) {
            Some(key) => Self::Indexed(key),
            None => Self::Structural(Box::new(proposition_with_canonical_binders(proposition))),
        }
    }
}

/// Only the checked fact suffix of each live arm contributes to a return join.
#[derive(Default)]
pub(in crate::surface::proof) struct ReturnJoinFacts(
    Option<BTreeMap<Proposition, Option<SyntaxProposition>>>,
);

// A discharged goal need not mean an impossible path. Once a nested
// arm proves the goal normally, later facts no longer cover every case.
struct ArmProgress<'a> {
    end: Proof<'a>,
    // Facts learned after a partial join may cover only the survivors.
    all_cases: Proof<'a>,
    departures: Departures,
    refuted: bool,
}

impl<'a> ArmProgress<'a> {
    fn new(entry: &Proof<'a>) -> Self {
        Self {
            end: entry.clone(),
            all_cases: entry.clone(),
            departures: Departures::default(),
            refuted: false,
        }
    }
}

// Sibling goals share a kernel proof cursor. Always keep the checked
// cursor, but collect facts only from the arm's live continuation.
type PropositionResult<'a> = ArmResult<(), Proof<'a>>;

fn retain_proposition_arm<'a>(
    root: &Proof<'a>,
    cursor: &mut Proof<'a>,
    assumption: Option<&CitedPremise>,
    arm: PropositionResult<'a>,
) -> Result<ArmResult<ReturnJoinFacts, ()>, ClickError> {
    let result = arm.map(|proof| *cursor = proof);
    let result = if result.continuation.is_some() && cursor.facts().holds_false() {
        // A fixed-state fact block (for example, loop otherwise) has no
        // proposition to close. In a proposition proof the kernel must also
        // discharge this child, so it cannot resurrect the parent at join.
        cursor.retire_refuted_proposition()?;
        result.refute()
    } else {
        result
    };
    result.try_map_state(|()| {
        let mut facts = ReturnJoinFacts::default();
        facts.include_with_case(root, cursor, assumption)?;
        Ok(facts)
    })
}

fn join_proposition_arms<'a, E>(
    result: ArmResult<ReturnJoinFacts, E>,
    join: impl FnOnce(ReturnJoinFacts, E) -> Result<Proof<'a>, ClickError>,
) -> Result<PropositionResult<'a>, ClickError> {
    let proof = join(result.continuation.unwrap_or_default(), result.evidence)?;
    Ok(ArmResult {
        continuation: (!proof.focused_discharged()).then_some(()),
        evidence: proof,
        departures: result.departures,
    })
}

impl ReturnJoinFacts {
    pub(in crate::surface::proof) fn contradiction() -> (Proposition, SyntaxProposition) {
        (
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true),
            SyntaxProposition::Value(crate::surface::bool_literal(false)),
        )
    }

    // Walk the incoming delta, never the inherited context.
    pub(in crate::surface::proof) fn join(self, next: Self) -> Result<Self, ClickError> {
        let (Some(current), Some(mut delta)) = (self.0, next.0) else {
            return Ok(Self::default());
        };
        crate::instrumentation::record_deterministic_work(delta.len());
        delta.retain(|key, spelling| {
            let Some(previous) = current.get(key) else {
                return false;
            };
            if previous.is_some() {
                *spelling = previous.clone();
            }
            true
        });
        Ok(Self(Some(delta)))
    }

    pub(in crate::surface::proof) fn include(
        &mut self,
        entry: &Proof<'_>,
        end: &Proof<'_>,
    ) -> Result<(), ClickError> {
        self.include_with_case(entry, end, None)
    }

    pub(in crate::surface::proof) fn include_with_case(
        &mut self,
        entry: &Proof<'_>,
        end: &Proof<'_>,
        case: Option<&CitedPremise>,
    ) -> Result<(), ClickError> {
        if end.facts().holds_false() {
            return Ok(());
        }
        let mut delta = end
            .facts()
            .introduced_since(entry.facts())
            .ok_or_else(|| entry.step_error("return join arm has a different fact lineage"))?;
        // The kernel may retain Not(P) while lowering the source
        // negation produces a complemented comparison. Export that
        // spelling only if the arm independently establishes it.
        if let Some(CitedPremise {
            spelling: SyntaxProposition::Not(_),
            kernel: lowered,
        }) = case
            && !entry.facts().contains_top_level(lowered)
            && !delta.contains(lowered)
            && crate::kernel::proof::fact_reasoning::holds_by_lookup_or_decision(
                end.facts().assumptions(),
                lowered,
            )
        {
            delta.push(lowered.clone());
        }
        let spelling = |fact: &Proposition| {
            end.context_surface_propositions()
                .and_then(|sources| sources.recorded_surface(fact))
                .or_else(|| end.local_surface_facts().recorded_surface(fact))
                .cloned()
                .or_else(|| {
                    let case = case?;
                    propositions_are_alpha_equal(&case.kernel, fact).then(|| case.spelling.clone())
                })
                // Check the names while the arm's binders are still in scope.
                .filter(|surface| end.join_spelling_has_parent_bindings(entry, surface))
        };
        self.intersect(delta, spelling);
        Ok(())
    }

    fn intersect(
        &mut self,
        delta: Vec<Proposition>,
        spelling: impl Fn(&Proposition) -> Option<SyntaxProposition>,
    ) {
        crate::instrumentation::record_deterministic_work(delta.len());
        let common = self.0.as_ref();
        self.0 = Some(
            delta
                .into_iter()
                .filter_map(|fact| {
                    let source = match common {
                        None => spelling(&fact),
                        Some(common) => common.get(&fact)?.clone().or_else(|| spelling(&fact)),
                    };
                    Some((fact, source))
                })
                .collect(),
        );
    }

    pub(in crate::surface::proof) fn into_common(
        self,
    ) -> impl Iterator<Item = (Proposition, SyntaxProposition)> {
        self.0
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(fact, surface)| Some((fact, surface?)))
    }
}

struct ConjunctArms<'proof, 'a, 'source> {
    parent: &'proof Proof<'a>,
    arms: &'source [ProofAllArm],
    lowered: Option<BTreeMap<ConjunctKey, VecDeque<(usize, Proposition)>>>,
    used: Vec<bool>,
    grouped: usize,
    label_errors: Vec<(usize, ClickError)>,
}

impl<'proof, 'a, 'source> ConjunctArms<'proof, 'a, 'source> {
    // Definedness of signed arithmetic can lower to a conjunction of
    // bounds. Match its label before splitting those bounds into leaves.
    fn may_group(label: &SyntaxProposition) -> bool {
        matches!(
            label,
            SyntaxProposition::And(..) | SyntaxProposition::Defined { .. }
        )
    }

    fn new(parent: &'proof Proof<'a>, arms: &'source [ProofAllArm]) -> Self {
        let mut grouped = 0;
        for arm in arms {
            crate::instrumentation::record_deterministic_work(1);
            grouped += usize::from(Self::may_group(parent.fact_spelling(&arm.proposition)));
        }
        Self {
            parent,
            arms,
            lowered: None,
            used: vec![false; arms.len()],
            grouped,
            label_errors: Vec::new(),
        }
    }

    fn take(&mut self, goal: &Proposition) -> Option<(usize, &'source ProofAllArm)> {
        let index = self.take_lowered(goal)?;
        self.used[index] = true;
        let arm = &self.arms[index];
        self.grouped -= usize::from(Self::may_group(self.parent.fact_spelling(&arm.proposition)));
        Some((index, arm))
    }

    fn take_lowered(&mut self, goal: &Proposition) -> Option<usize> {
        let grouped = matches!(goal, Proposition::And(..));
        if grouped && self.grouped == 0 {
            return None;
        }
        // All sibling obligations inherit the same bindings and assumptions.
        // Only labels that need structural comparison are lowered, once per
        // written arm against the scope shared by the children.
        let lowered = self.lowered.get_or_insert_with(|| {
            let mut lowered = BTreeMap::<_, VecDeque<_>>::new();
            for (index, arm) in self
                .arms
                .iter()
                .enumerate()
                .filter(|(index, _)| !self.used[*index])
            {
                crate::instrumentation::record_deterministic_work(1);
                match self.parent.lower_conjunct_label(&arm.proposition) {
                    Ok(label) => lowered
                        .entry(ConjunctKey::of(&label))
                        .or_default()
                        .push_back((index, label)),
                    Err(error) => self.label_errors.push((index, error)),
                }
            }
            lowered
        });
        let mut lookup = |goal: &Proposition| {
            let candidates = lowered.get_mut(&ConjunctKey::of(goal))?;
            while candidates
                .front()
                .is_some_and(|(index, _)| self.used[*index])
            {
                candidates.pop_front();
            }
            // The identity indexes the labels in this explicit block. The
            // ordinary check also compares the non-memory storage of predicates.
            let matching = candidates.iter().position(|(index, label)| {
                !self.used[*index] && propositions_are_alpha_equal(label, goal)
            })?;
            candidates.remove(matching).map(|(index, _)| index)
        };
        lookup(goal).or_else(|| {
            let mirror = crate::kernel::proof::fact_reasoning::mirrored_comparison_leaf(goal)?;
            lookup(&mirror)
        })
    }

    fn unmatched_label_error(&self) -> Option<ClickError> {
        self.label_errors
            .iter()
            .find(|(index, _)| !self.used[*index])
            .map(|(_, error)| error.clone())
    }
}

/// Evidence for an active fact goal. The sequence stack owns the source
/// cursor and decides when control passes back to the enclosing outcome.
pub(in crate::surface::proof) struct ReturnInterface<'a> {
    scope: ProofScope<'a>,
    progress: ArmProgress<'a>,
    current: Proof<'a>,
    closer: Option<&'static str>,
}

impl<'a> ReturnInterface<'a> {
    pub(in crate::surface::proof) fn open(
        state: &Proof<'a>,
        goal: SyntaxProposition,
    ) -> Result<Self, ClickError> {
        let scope = state.driver().open_have(goal)?;
        Ok(Self {
            progress: ArmProgress::new(scope.body()),
            current: scope.body().clone(),
            scope,
            closer: None,
        })
    }

    pub(in crate::surface::proof) fn current(&self) -> &Proof<'a> {
        &self.current
    }

    pub(in crate::surface::proof) fn step(
        &mut self,
        tactic: &ProofTactic,
        source: usize,
    ) -> Result<(), ClickError> {
        let site = self.current.site().at_source_tactic(source);
        if let Some(closer) = self.closer {
            return Err(self.current.at_site(&site).step_error(format!(
                "`{}` follows a goal-closing tactic: `{closer}` already closed this goal",
                tactic_name(tactic)
            )));
        }
        let mut pending = None;
        let done = self.current.driver().run_linear_script(
            std::slice::from_ref(tactic),
            std::slice::from_ref(&site),
            &mut None,
            Some(&mut pending),
            !implicit_solve_disabled(),
            false,
            Some(&mut self.progress),
            None,
        )?;
        if done.is_some() {
            self.closer = Some(tactic_name(tactic));
        }
        self.current = done.or(pending).ok_or_else(|| {
            self.current
                .at_site(&site)
                .step_error("could not check the return interface step")
        })?;
        Ok(())
    }

    pub(in crate::surface::proof) fn resume(
        self,
        joining: bool,
    ) -> Result<(Proof<'a>, ProofCertificate), ClickError> {
        let Self {
            scope,
            mut progress,
            current,
            closer,
        } = self;
        let completed = closer.is_some();
        if joining {
            let (done, pending) = if completed {
                (Some(current), None)
            } else {
                (None, Some(current))
            };
            return ProofDriver::join_interface(scope, done, pending, progress);
        }
        if current.arm_context_covers_all_cases() {
            progress.all_cases = current.clone();
        }
        let checked = current.certificate_since(&scope.body().checkpoint())?;
        let resumed =
            scope.finish_proposition_interface_arm(&progress.all_cases, &current, completed)?;
        Ok((resumed, checked))
    }
}

struct PropositionArmInterface<'a> {
    assertions: &'a [ProofAssertion],
    goal: CitedPremise,
    introductions: Option<crate::kernel::LoweringIntroductions>,
}

impl<'a> PropositionArmInterface<'a> {
    fn at_join(proof: &Proof<'_>, assertions: &'a [ProofAssertion]) -> Result<Self, ClickError> {
        let mut facts = assertions.iter().map(|assertion| match assertion {
            ProofAssertion::Fact(fact) => Ok(fact.clone()),
            ProofAssertion::Resource(_) => Err(proof
                .step_error("a proposition proof's `ensuring` interface can only contain facts")),
        });
        let goal = facts
            .try_fold(None, |left, right| {
                let right = right?;
                Ok::<_, ClickError>(Some(match left {
                    None => right,
                    Some(left) => SyntaxProposition::And(Box::new(left), Box::new(right)),
                }))
            })?
            .unwrap_or_else(|| crate::surface::bool_truth(crate::surface::bool_literal(true)));
        // Resolve names and evaluation conditions once outside all
        // branches. A constructor's payload cannot bind an interface name.
        let (kernel, introductions) =
            super::execution_planning::without_open_obligation_probe(|| {
                proof.lower_surface_goal_recording_introductions(&goal, "branch ensuring")
            })?;
        let spelling = super::smart_closures::observed_native_arithmetic(&kernel, &goal);
        Ok(Self {
            assertions,
            goal: CitedPremise { kernel, spelling },
            introductions,
        })
    }

    fn open<'p>(&self, arm: &Proof<'p>) -> Result<ProofScope<'p>, ClickError> {
        // Each arm owes its own proof in its own branch. Only the statement
        // and the introductions belonging to that statement are shared.
        arm.begin_lowered_have(
            self.goal.spelling.clone(),
            self.goal.kernel.clone(),
            self.introductions.clone(),
        )
    }
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Interpret the author's initializer on the focused entry obligation.
    /// Its source indices and nested expansions belong to the script driver.
    pub(in crate::surface::proof) fn check_loop_initializer(
        &self,
        loop_index: usize,
        source: &FrontierLoopProofSource,
        proof: &SourceProof,
        mut expansion_capture: Option<&mut ExpansionCapture>,
    ) -> Result<Proof<'a>, ClickError> {
        let root = self.proof.clone();
        let initialize_site = source.proof_site.as_ref();
        let tactics = match proof.tactics() {
            Some([]) | None => &[ProofTactic::Close][..],
            Some(tactics) => tactics,
        };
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
        Ok(checked)
    }

    /// Checks source whose caller has already selected this Proof driver as
    /// the semantic authority. Explicit operation failures propagate instead
    /// of being converted into a compatibility miss; recursive scopes and
    /// branch arms inherit the same rule.
    #[cfg(test)]
    pub(in crate::surface::proof) fn try_authoritative_linear_script(
        &self,
        tactics: &[ProofTactic],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .try_authoritative_linear_script_reporting(tactics, &mut None, None, false)
    }

    /// [`Self::try_authoritative_linear_script`], also reporting why the body
    /// declined. A caller that turns the decline into a user-facing error
    /// needs the written step to name, not only that some route said no.
    pub(in crate::surface::proof) fn try_authoritative_linear_script_reporting(
        &self,
        tactics: &[ProofTactic],
        declined: &mut Option<LinearScriptDecline>,
        unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        // Address each tactic's diagnostics by its position in the block the
        // user wrote, so a failure inside one `have` body is distinguishable
        // from the same failure inside another.
        let sites = (0..tactics.len())
            .map(|index| driver_proof.site().at_block_position(index))
            .collect::<Vec<_>>();
        driver_proof.driver().try_addressed_linear_script(
            tactics,
            &sites,
            declined,
            unfinished,
            implicit_tail,
        )
    }

    /// Each tactic keeps its written site. An arm runs its own block, then
    /// the enclosing script resumes once on the joined proof.
    pub(in crate::surface::proof) fn try_addressed_linear_script(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        declined: &mut Option<LinearScriptDecline>,
        unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        driver_proof.driver().run_addressed_linear_script(
            tactics,
            sites,
            declined,
            unfinished,
            implicit_tail && !crate::surface::proof::proof_object::implicit_solve_disabled(),
        )
    }

    /// [`Self::try_authoritative_linear_script`], also keeping the proof a
    /// body left with its focused goal still open, so a caller refusing the
    /// body can name the goal it stopped at. Only a script that ran every
    /// written step (in its own block or in a proof `if`, `cases` or `both`
    /// arm) leaves one; a declined step leaves none.
    pub(in crate::surface::proof) fn try_authoritative_linear_script_leaving_open(
        &self,
        tactics: &[ProofTactic],
        unfinished: &mut Option<Proof<'a>>,
        implicit_tail: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .try_authoritative_linear_script_reporting(
                tactics,
                &mut None,
                Some(unfinished),
                implicit_tail,
            )
    }

    fn run_proposition_arm(
        &self,
        body: &[ProofTactic],
        sites: &[ProofStepSite],
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
    ) -> Result<PropositionResult<'a>, ClickError> {
        let scope = interface
            .map(|interface| interface.open(self.proof))
            .transpose()?;
        let entry = scope.as_ref().map_or(self.proof, |scope| scope.body());
        let mut progress = ArmProgress::new(entry);
        let mut pending = None;
        let mut arm = LiveArm::proposition(scope.as_ref());
        let done = entry.driver().run_linear_script(
            body,
            sites,
            &mut None,
            Some(&mut pending),
            implicit_tail,
            false,
            Some(&mut progress),
            Some(&mut arm),
        )?;
        let done = match arm.end(done, false, |done, _| {
            done.map(|proof| ArmResult::continuing((), proof).finish())
                .ok_or_else(|| {
                    self.proof
                        .step_error("finishing arm did not prove the enclosing proposition")
                })
        }) {
            std::ops::ControlFlow::Break(completed) => return completed,
            std::ops::ControlFlow::Continue(done) => done,
        };
        if let Some(scope) = scope {
            let (proof, _) = Self::join_interface(scope, done, pending, progress)?;
            return Ok(ArmResult::continuing((), proof));
        }
        let proof = done.or(pending).ok_or_else(|| {
            self.proof
                .step_error("proposition arm did not complete its proof")
        })?;
        let mut checked = ArmResult::continuing((), proof).after(progress.departures);
        if checked.evidence.focused_discharged() {
            checked = if progress.refuted {
                checked.refute()
            } else {
                checked.finish()
            };
        }
        Ok(checked)
    }

    fn join_interface(
        scope: ProofScope<'a>,
        completed: Option<Proof<'a>>,
        pending: Option<Proof<'a>>,
        end: ArmProgress<'a>,
    ) -> Result<(Proof<'a>, ProofCertificate), ClickError> {
        let entry = scope.body();
        let marker = entry.checkpoint();
        let all_cases = pending
            .as_ref()
            .filter(|proof| proof.arm_context_covers_all_cases())
            .cloned()
            .unwrap_or(end.all_cases);
        let completed = match (completed, pending) {
            (Some(proof), _) => proof,
            (_, Some(proof)) => proof.driver().apply_close()?,
            _ => {
                return Err(entry.step_error("joining arm did not establish its interface"));
            }
        };
        let checked = completed.certificate_since(&marker)?;
        let mut common = ReturnJoinFacts::default();
        common.include(entry, &all_cases)?;
        let mut shared = common.into_common().collect::<Vec<_>>();
        // A proof of the interface alone says nothing about reachability.
        // Only a checked contradiction covering the entire arm can cross
        // this scope as false, including a refutation by exhaustive cases.
        if end.refuted {
            shared.push(ReturnJoinFacts::contradiction());
        }
        let resumed = scope.join_proposition_interface_arm(completed, shared)?;
        Ok((resumed, checked))
    }

    fn run_joining_proposition_cases(
        &self,
        arms: &[ProofCaseArm],
        disjunction: CitedPremise,
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
    ) -> Result<PropositionResult<'a>, ClickError> {
        let (_, leading) = arms
            .split_last()
            .expect("a case split has at least two arms");
        let prepared = self.proof;
        let guards = disjunction
            .alternatives()
            .ok_or_else(|| prepared.step_error("a case list must lower to a disjunction"))?;
        let (split_proof, split, ids) =
            prepared.split_focused_cases(&disjunction.spelling, disjunction.kernel)?;
        let marker = split_proof.checkpoint();
        let mut entered = split_proof.clone();
        let result = interpret_arms(
            ids.into_iter().zip(guards).enumerate(),
            |(side, (branch, guard))| {
                let arm = entered
                    .focus_branch(branch)?
                    .restore_branch_local_scope_from(&split_proof);
                let checked = if side == 0 && leading.len() > 1 {
                    // The kernel certifies the left-associated disjunction
                    // one binary split at a time.
                    arm.driver().run_joining_proposition_cases(
                        leading,
                        guard.clone(),
                        site,
                        implicit_tail,
                        interface,
                    )?
                } else {
                    let index = if side == 0 { 0 } else { arms.len() - 1 };
                    let body = arms[index].tactics();
                    let name = if arms.len() == 2 {
                        ["left", "right"][side]
                    } else {
                        "case"
                    };
                    let locations = (0..body.len())
                        .map(|slot| site.in_arm(index, name, slot))
                        .collect::<Vec<_>>();
                    arm.driver()
                        .run_proposition_arm(body, &locations, implicit_tail, interface)?
                };
                retain_proposition_arm(prepared, &mut entered, Some(&guard), checked)
            },
            ReturnJoinFacts::join,
        )?;
        join_proposition_arms(result, |facts, _| {
            entered.join_proposition_branch(prepared, &marker, split, ids, facts, |left, right| {
                ProofStep::Cases {
                    disjunction: disjunction.spelling,
                    ensuring: interface.map(|interface| interface.assertions.to_vec()),
                    left_proof: Box::new(left),
                    right_proof: Box::new(right),
                }
            })
        })
    }

    fn run_joining_pure_match(
        &self,
        root: &Proof<'a>,
        plan: &super::proof_object::PureMatchPlan,
        source: &ProofMatch,
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
    ) -> Result<PropositionResult<'a>, ClickError> {
        let branches = plan.joining_arms();
        let marker = self.proof.checkpoint();
        let mut entered = self.proof.clone();
        let mut trace = root.new_pure_match_trace(source);
        let result = interpret_arms(
            source.arms.iter().zip(branches).enumerate(),
            |(index, (pattern, &branch))| {
                let (arm, equation) = entered
                    .focus_branch(branch)?
                    .restore_branch_local_scope_from(root)
                    .enter_pure_match_case(plan, index)?;
                let arm_marker = arm.checkpoint();
                let sites = (0..pattern.tactics.len())
                    .map(|slot| site.in_arm(index, "case", slot))
                    .collect::<Vec<_>>();
                let case = equation.as_ref().and_then(|equation| {
                    Proof::nullary_match_case(&source.scrutinee, pattern, equation)
                });
                let checked = arm.driver().run_proposition_arm(
                    &pattern.tactics,
                    &sites,
                    implicit_tail,
                    interface,
                )?;
                let result = retain_proposition_arm(root, &mut entered, case.as_ref(), checked)?;
                let certificate = entered.certificate_since(&arm_marker)?;
                if let Some(trace) = &mut trace {
                    let equation = equation
                        .as_ref()
                        .expect("traced constructor case checked its equation");
                    trace.arms[index] = Some(entered.pure_match_arm_trace(
                        &arm,
                        &arm_marker,
                        source,
                        index,
                        equation,
                    ));
                }
                Ok(result.map(|_| certificate))
            },
            ReturnJoinFacts::join,
        )?;
        join_proposition_arms(result, |facts, certificates| {
            entered
                .join_pure_match_arms(plan, root, facts)?
                .finish_execution_match(&marker, source, certificates, trace)
        })
    }

    /// Keep the kernel's binary splits and joins in goal order. Source sites
    /// retain the written arm index even when its proof runs earlier or later.
    fn run_conjunct_proofs(
        &self,
        arms: &mut ConjunctArms<'_, 'a, '_>,
        site: &ProofStepSite,
        mut unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
        at_root: bool,
    ) -> Result<Option<(Proof<'a>, Option<Arc<SyntaxProposition>>)>, ClickError> {
        let proof = self.proof;
        let Some(goal) = proof.goal() else {
            return Err(proof.step_error("`all` requires a conjunction goal"));
        };
        if !at_root && let Some((index, arm)) = arms.take(goal) {
            let sites = (0..arm.tactics.len())
                .map(|position| site.in_arm(index, "conjunct", position))
                .collect::<Vec<_>>();
            return Ok(proof
                .driver()
                .run_addressed_linear_script(
                    &arm.tactics,
                    &sites,
                    &mut None,
                    unfinished,
                    implicit_tail,
                )?
                .map(|done| (done, Some(Arc::new(arm.proposition.clone())))));
        }
        if !proof.has_conjunctive_goal() {
            if let Some(error) = arms.unmatched_label_error() {
                return Err(error);
            }
            return Err(proof.step_error(if at_root {
                "`all` requires a conjunction goal"
            } else {
                "`all` is missing an arm for this conjunct"
            }));
        }
        let (split_proof, split, ids) = proof.split_focused_both()?;
        let Some((left, left_label)) = split_proof
            .focus_branch(ids[0])?
            .driver()
            .run_conjunct_proofs(arms, site, unfinished.as_deref_mut(), implicit_tail, false)?
        else {
            return Ok(None);
        };
        let Some((right, right_label)) = left
            .restore_induction_scope_from(&split_proof)
            .focus_branch(ids[1])?
            .driver()
            .run_conjunct_proofs(arms, site, unfinished, implicit_tail, false)?
        else {
            return Ok(None);
        };
        let marker = split_proof
            .checkpoint()
            .with_conjunct_labels([left_label, right_label]);
        Ok(Some((right.join_focused_both(&marker, split, ids)?, None)))
    }

    pub(in crate::surface::proof) fn apply_scoped_intro(
        &self,
        binder: Option<&SurfaceBinder>,
        body: &[ProofTactic],
        implicit_tail: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let parent = self.proof;
        let step = binder
            .cloned()
            .map_or(ProofStep::Intro, ProofStep::IntroBinder);
        let introduced = self.apply_scoped_intro_step(step)?;
        let range_opened = parent
            .opens_scoped_range(&introduced)
            .then(|| {
                introduced
                    .driver()
                    .apply_scoped_intro_step(ProofStep::Intro)
            })
            .transpose()?;
        let opened = range_opened.as_ref().unwrap_or(&introduced);
        let sites = (0..body.len())
            .map(|index| parent.site().in_arm(0, "intro", index))
            .collect::<Vec<_>>();
        let completed = opened
            .driver()
            .run_addressed_linear_script(body, &sites, &mut None, None, implicit_tail)?
            .ok_or_else(|| parent.step_error("the `intro` block must prove its opened goal"))?;
        parent.finish_scoped_intro(&introduced, opened, completed)
    }

    pub(in crate::surface::proof) fn apply_close(&self) -> Result<Proof<'a>, ClickError> {
        match self.apply_step(ProofStep::CloseByFact) {
            Ok(closed) => Ok(closed),
            Err(error)
                if error.verification_stopped()
                    || crate::surface::proof::implicit_solve_scope::checked_only() =>
            {
                Err(error.with_failed_tactic("close"))
            }
            Err(_) => {
                let _timing = TacticTiming::followup_search("close");
                let _origin = crate::surface::proof_trace::TraceOrigin::enter(Some("close"));
                let mut search = attempt::search_scope("close fallback");
                let (result, checks) =
                    crate::surface::proof_diagnostics::capture_check_observations(|| {
                        crate::surface::proof::ProofSearch::try_solve_closure(self.proof)
                    });
                match result {
                    Ok(Some(closed)) => {
                        search.succeed();
                        Ok(closed)
                    }
                    result => Err(result
                        .err()
                        .unwrap_or_else(|| self.proof.solve_failure())
                        .with_failed_tactic("close")
                        .with_check_observations(checks)
                        .with_search_failures(search.finish())),
                }
            }
        }
    }

    pub(in crate::surface::proof) fn run_addressed_linear_script(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        declined: &mut Option<LinearScriptDecline>,
        unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        self.run_linear_script(
            tactics,
            sites,
            declined,
            unfinished,
            implicit_tail,
            true,
            None,
            None,
        )
    }

    /// Check a step of a fixed-state script that publishes facts without
    /// having a proposition of its own to discharge.
    pub(in crate::surface::proof) fn run_fixed_state_fact_step(
        &self,
        tactic: &ProofTactic,
    ) -> Result<Proof<'a>, ClickError> {
        let mut end = None;
        let mut declined = None;
        self.run_linear_script(
            std::slice::from_ref(tactic),
            std::slice::from_ref(self.proof.site()),
            &mut declined,
            Some(&mut end),
            !crate::surface::proof::proof_object::implicit_solve_disabled(),
            false,
            None,
            None,
        )?;
        end.ok_or_else(|| {
            self.proof.step_error(format!(
                "could not check `{}` as a fixed-state proof step",
                tactic_name(tactic)
            ))
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn run_linear_script(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        declined: &mut Option<LinearScriptDecline>,
        mut unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
        close_on_end: bool,
        mut arm_end: Option<&mut ArmProgress<'a>>,
        arm: Option<&mut LiveArm<(), Option<&ProofScope<'a>>>>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        debug_assert_eq!(tactics.len(), sites.len());
        let solve = |proof: &Proof<'a>| {
            crate::surface::proof_diagnostics::capture_check_observations(|| {
                crate::surface::proof::ProofSearch::try_solve_closure(proof)
            })
        };
        let finish = |proof: Proof<'a>, unfinished: Option<&mut Option<Proof<'a>>>, close: bool| {
            if proof.focused_discharged() {
                Ok(Some(proof))
            } else if implicit_tail && close {
                check_verification_deadline()?;
                let _timing = TacticTiming::new(
                    proof.claim_label().as_str(),
                    0,
                    0,
                    &ProofTactic::ImplicitSolve,
                    0,
                );
                let _origin =
                    crate::surface::proof_trace::TraceOrigin::enter_implicit("implicit tail");
                let mut search = attempt::search_scope("implicit script tail");
                let (result, checks) = solve(&proof);
                check_verification_deadline()
                    .map_err(|error| proof.attach_step_diagnostic(error))?;
                let error = match result {
                    Ok(Some(closed)) => {
                        search.succeed();
                        return Ok(Some(closed));
                    }
                    Ok(None) => proof.solve_failure(),
                    Err(error) => error,
                };
                Err(error
                    .with_check_observations(checks)
                    .with_search_failures(search.finish()))
            } else {
                if let Some(unfinished) = unfinished {
                    *unfinished = Some(proof);
                }
                Ok(None)
            }
        };
        let pure_source = matches!(driver_proof.context.as_ref(), ProofContext::Pure(_))
            || driver_proof.is_loop_entry_goal();
        if tactics.is_empty() && !implicit_tail && arm_end.is_none() {
            *declined = Some(LinearScriptDecline::Shape);
            return Ok(None);
        }
        let mut proof = driver_proof.clone();
        let mut borrowed = false;
        // The proof cursor also holds certificates for discharged goals.
        // Keep it for the caller even when no continuation survives.
        let mut close_on_end = close_on_end;
        let mut refusal = None;
        // A declined attempt has neither a live proof nor a checked departure.
        let mut decline = |reason| {
            refusal = Some(reason);
            Ok(ArmResult {
                continuation: None,
                evidence: (),
                departures: Departures::default(),
            })
        };
        let steps = tactics.iter().enumerate();
        let is_finish = |(_, tactic): &(usize, &ProofTactic)| matches!(tactic, ProofTactic::Finish);
        interpret_script(arm, steps, is_finish, |(index, tactic), event| {
            proof = proof.at_site(&sites[index]);
            let tactic = match tactic {
                ProofTactic::Readings(readings) => readings
                    .select(proof.naming_state())
                    .map_err(|error| proof.attach_step_diagnostic(error))?,
                tactic => tactic,
            };
            if let Some(progress) = arm_end.as_deref_mut()
                && proof.arm_context_covers_all_cases()
            {
                progress.all_cases = proof.clone();
            }
            match event {
                ScriptStep::AfterClose => {
                    let closer = tactic_name(&tactics[index - 1]);
                    let name = tactic_name(tactic);
                    return Err(proof.step_error(format!(
                        "`{name}` follows a goal-closing tactic: `{closer}` already closed this goal",
                    )));
                }
                ScriptStep::Finish(target) => {
                    if borrowed {
                        return Err(
                            proof.step_error("a resource refutation cannot leave through finish()")
                        );
                    }
                    if let Some(scope) = target {
                        let progress = arm_end.as_ref().expect("interface arm progress");
                        proof = scope.finish_proposition_interface_arm(
                            &progress.all_cases,
                            &proof,
                            proof.focused_discharged(),
                        )?;
                    }
                    proof = proof.at_site(&sites[index]).retain_arm_finish();
                    arm_end = None;
                    unfinished = None;
                    close_on_end = true;
                    return Ok(ArmResult::continuing((), ()));
                }
                ScriptStep::Run => {}
            }
            let _timing = if pure_source {
                proof.site().written_source_tactic_path().and_then(|path| {
                    TacticTiming::pure_source(proof.claim_label().as_str(), path, tactic)
                })
            } else {
                None
            };
            let _origin = super::timing::trace_origin(tactic);
            let nested_capture = proof.begin_nested_tactic_capture();
            // Save the last open context. A closer may refine its own goal
            // under additional assumptions, which belong to that proof only.
            if let Some(progress) = arm_end.as_deref_mut()
                && !progress.departures.finished
            {
                progress.end = proof.clone();
            }
            let mut result = ArmResult::continuing((), ());
            match tactic {
                step if arm_end.is_some() && SourceContext::requires_outcome_resource(step) => {
                    let resource = SourceContext::PostExecution
                        .leaf_step(step)
                        .ok_or_else(|| proof.unsupported_operation_error(tactic_name(step)))?;
                    proof = proof.check_return_arm_resource_step(|local| {
                        local.driver().apply_step_at(resource, usize::MAX)
                    })?;
                    borrowed = true;
                }
                ProofTactic::CloseUnreachable => {
                    proof.check_return_arm_contradiction()?;
                    proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
                }
                ProofTactic::IntroBlock { binder, body } => {
                    proof =
                        proof
                            .driver()
                            .apply_scoped_intro(binder.as_ref(), body, implicit_tail)?;
                }
                ProofTactic::ApplyFact(fact) => {
                    proof = proof.driver().apply_fact_application(fact)?;
                }
                ProofTactic::ApplyTheorem(application) => {
                    proof = proof.driver().apply_theorem_application(application)?;
                }
                ProofTactic::Induct { .. } | ProofTactic::ApplyInduction { .. } => {
                    let step = SourceContext::PureGoal
                        .leaf_step(tactic)
                        .ok_or_else(|| proof.unsupported_operation_error(tactic_name(tactic)))?;
                    proof = proof.driver().apply_induction_application(step)?;
                }
                ProofTactic::Close => {
                    proof = proof.driver().apply_close()?;
                }
                ProofTactic::Solve => {
                    let mut search = attempt::search_scope("written solve");
                    let (selected, checks) = solve(&proof);
                    let selected = match selected {
                        Ok(selected) => selected,
                        Err(error) => {
                            return Err(error
                                .with_check_observations(checks)
                                .with_search_failures(search.finish()));
                        }
                    };
                    let Some(closed) = selected else {
                        return Err(proof
                            .solve_failure()
                            .with_check_observations(checks)
                            .with_search_failures(search.finish()));
                    };
                    search.succeed();
                    proof = closed;
                }
                ProofTactic::Deduce(deduce) => {
                    let mut search = attempt::search_scope("written deduce");
                    let (selected, checks) =
                        crate::surface::proof_diagnostics::capture_check_observations(|| {
                            proof.driver().select_deduction(&deduce.premises)
                        });
                    check_verification_deadline()?;
                    let Ok((Some(closed), _)) = selected else {
                        // Preserve arithmetic's own refusal alongside theorem
                        // discovery: it says why the listed
                        // premises fall short, as `arithmetic() using`
                        // reported it.
                        let arithmetic = match selected.and_then(|(_, premises)| {
                            proof.driver().apply_cited_arithmetic(&premises)
                        }) {
                            Err(error) => {
                                // The reason without its location prefix,
                                // which the report already gives.
                                let summary = error.raw_summary();
                                let reason = summary
                                    .find("` proof step tactic")
                                    .and_then(|at| summary[at..].find(": ").map(|end| at + end + 2))
                                    .map_or(summary, |start| &summary[start..]);
                                // A goal outside arithmetic's fragment has
                                // nothing to add about the premises.
                                if reason.starts_with("arithmetic requires a supported") {
                                    String::new()
                                } else {
                                    format!("; {reason}")
                                }
                            }
                            Ok(_) => String::new(),
                        };
                        check_verification_deadline()?;
                        return Err(proof.step_error(format!("`deduce` could not prove the current goal from only its listed premises{arithmetic}")).with_check_observations(checks).with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch).with_search_failures(search.finish()));
                    };
                    search.succeed();
                    proof = closed;
                }
                ProofTactic::Have(have) => {
                    let scope = proof
                        .driver()
                        .open_have(have.proposition.clone())?
                        .name_have(have.name.clone());
                    let source_proof = have.checking_proof();
                    let _origin = source_proof.uses_implicit_tail().then(|| {
                        crate::surface::proof_trace::TraceOrigin::enter_implicit("implicit solve")
                    });
                    let selected = match source_proof.as_ref() {
                        SourceProof::Tactic(SmartTactic::ImplicitTail) => {
                            let Some(selected) = scope.driver().try_solve_closure()? else {
                                // The omitted body runs `close()`: its
                                // miss is refused there, with the `have`'s
                                // goal, not declined to the enclosing claim.
                                let body = scope.body();
                                let solve = body.at_site(&body.site().at_block_position(0));
                                return Err(solve
                                    .step_error(format!(
                                        "`close()` could not prove `{}`",
                                        describe_click_proposition(&have.proposition)
                                    ))
                                    .with_proof_refusal(
                                        crate::surface::ProofRefusal::UnsuccessfulSearch,
                                    ));
                            };
                            Some(selected)
                        }
                        SourceProof::Default | SourceProof::Tactic(SmartTactic::Solve) => {
                            let selected = scope.driver().try_solve_closure()?;
                            if selected.is_none() {
                                return decline(LinearScriptDecline::UnsuccessfulSearch(index));
                            }
                            selected
                        }
                        SourceProof::Script(body) => {
                            scope.driver().try_authoritative_linear_script_reporting(
                                body,
                                &mut None,
                                &mut None,
                                implicit_tail,
                            )?
                        }
                    };
                    let Some(selected) = selected else {
                        return decline(LinearScriptDecline::Step(index));
                    };
                    proof = selected.join()?;
                }
                ProofTactic::If(proof_if) => {
                    let interface = proof_if
                        .ensuring
                        .as_deref()
                        .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                        .transpose()?;
                    let (split_proof, split, ids, guards) =
                        proof.split_focused_if(proof_if.condition.clone())?;
                    let marker = split_proof.checkpoint();
                    let mut entered = split_proof.clone();
                    let arms = interpret_arms(
                        [
                            ("then", &proof_if.then_tactics, &guards[0]),
                            ("else", &proof_if.else_tactics, &guards[1]),
                        ]
                        .into_iter()
                        .enumerate(),
                        |(arm, (name, body, condition))| {
                            let locations = (0..body.len())
                                .map(|slot| sites[index].in_arm(arm, name, slot))
                                .collect::<Vec<_>>();
                            let checked = entered
                                .focus_branch(ids[arm])?
                                .restore_branch_local_scope_from(&split_proof)
                                .driver()
                                .run_proposition_arm(
                                    body,
                                    &locations,
                                    implicit_tail,
                                    interface.as_ref(),
                                )?;
                            retain_proposition_arm(&proof, &mut entered, Some(condition), checked)
                        },
                        ReturnJoinFacts::join,
                    )?;
                    let joined = join_proposition_arms(arms, |common_facts, _| {
                        entered.join_proposition_branch(
                            &proof,
                            &marker,
                            split,
                            ids,
                            common_facts,
                            |left, right| ProofStep::If {
                                condition: proof_if.condition.clone(),
                                ensuring: proof_if.ensuring.clone(),
                                then_proof: Box::new(left),
                                else_proof: Box::new(right),
                            },
                        )
                    })?;
                    result = joined.map(|joined| proof = joined.at_site(&sites[index]));
                }
                ProofTactic::All(all) => {
                    let mut arms = ConjunctArms::new(&proof, &all.arms);
                    let Some((done, _)) = proof.driver().run_conjunct_proofs(
                        &mut arms,
                        &sites[index],
                        unfinished.as_deref_mut(),
                        implicit_tail,
                        true,
                    )?
                    else {
                        return decline(LinearScriptDecline::Step(index));
                    };
                    if let Some(extra) = arms.used.iter().position(|used| !used) {
                        proof.lower_conjunct_label(&arms.arms[extra].proposition)?;
                        return Err(proof.step_error(format!(
                            "`all` arm {} has no corresponding conjunct",
                            extra + 1
                        )));
                    }
                    proof = done.at_site(&sites[index]);
                }
                ProofTactic::Both(both) => {
                    // A `both` arm proves one conjunct and continues nothing.
                    let own_arm_sites = |arm: usize, name: &'static str, written: usize| {
                        (0..written)
                            .map(|position| sites[index].in_arm(arm, name, position))
                            .collect::<Vec<_>>()
                    };
                    let left_sites = own_arm_sites(0, "left", both.left_tactics.len());
                    let right_sites = own_arm_sites(1, "right", both.right_tactics.len());
                    let (split_proof, split, ids) = proof.split_focused_both()?;
                    let marker = split_proof.conjunction_checkpoint(ids)?;
                    let Some(left_done) = split_proof
                        .focus_branch(ids[0])?
                        .driver()
                        .run_addressed_linear_script(
                            &both.left_tactics,
                            &left_sites,
                            &mut None,
                            unfinished.as_deref_mut(),
                            implicit_tail,
                        )?
                    else {
                        return decline(LinearScriptDecline::Step(index));
                    };
                    let Some(both_done) = left_done
                        .restore_induction_scope_from(&split_proof)
                        .focus_branch(ids[1])?
                        .driver()
                        .run_addressed_linear_script(
                            &both.right_tactics,
                            &right_sites,
                            &mut None,
                            unfinished.as_deref_mut(),
                            implicit_tail,
                        )?
                    else {
                        return decline(LinearScriptDecline::Step(index));
                    };
                    proof = both_done
                        .join_focused_both(&marker, split, ids)?
                        .at_site(&sites[index]);
                }
                ProofTactic::Match(source) => {
                    let interface = source
                        .ensuring
                        .as_deref()
                        .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                        .transpose()?;
                    let (prepared, plan) = proof.prepare_pure_match(source)?;
                    let joined = prepared.driver().run_joining_pure_match(
                        &proof,
                        &plan,
                        source,
                        &sites[index],
                        implicit_tail,
                        interface.as_ref(),
                    )?;
                    result = joined.map(|joined| proof = joined.at_site(&sites[index]));
                }
                ProofTactic::Cases(proof_cases) => {
                    let interface = proof_cases
                        .ensuring
                        .as_deref()
                        .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                        .transpose()?;
                    // Check coverage once. Each binary split grants its
                    // left child the corresponding checked sub-disjunction.
                    let spelling = crate::surface::case_arms_disjunction(proof_cases.arms());
                    let (prepared, kernel) = proof.driver().prove_cases_disjunction(&spelling)?;
                    let joined = prepared.driver().run_joining_proposition_cases(
                        proof_cases.arms(),
                        CitedPremise { kernel, spelling },
                        &sites[index],
                        implicit_tail,
                        interface.as_ref(),
                    )?;
                    result = joined.map(|joined| proof = joined.at_site(&sites[index]));
                }
                tactic => {
                    if matches!(tactic, ProofTactic::Sorry) {
                        // Admitted only as a complete body (a `have` body
                        // reaching this runner, or a direct engine call with
                        // a single tactic). A bare `sorry` among other
                        // tactics would cover an unbounded suffix, so it is
                        // rejected to keep holes minimal.
                        if tactics.len() != 1 {
                            return Err(proof.step_error(
                                "`sorry` is only allowed as a complete `have` body or a complete contract proof body; it cannot cover a suffix of other tactics",
                            ));
                        }
                        if !crate::surface::verification::sorry_is_allowed() {
                            return Err(proof.step_error(
                                "`sorry` requires `click verify --allow-sorry`; it is a dev-only proof hole and never verifies in the gate",
                            ));
                        }
                        let label = proof
                            .written_goal()
                            .map(|written| written.diagnostic_text())
                            .map(|goal| format!("have {goal}"))
                            .unwrap_or_else(|| "have (goal unavailable)".to_string());
                        crate::surface::verification::record_sorry_admission(label, String::new());
                        proof = proof.admit_focused_goal_for_sorry()?;
                        return Ok(ArmResult::continuing((), ()).finish());
                    }
                    let step = SourceContext::PureGoal
                        .leaf_step(tactic)
                        .ok_or_else(|| proof.unsupported_operation_error(tactic_name(tactic)))?;
                    proof = proof.driver().apply_step(step)?;
                }
            }
            if let Some(progress) = arm_end.as_deref_mut() {
                progress.departures |= result.departures;
                if proof.focused_discharged() {
                    progress.refuted = !progress.departures.finished
                        && (result.departures.refuted || progress.end.facts().holds_false());
                    progress.departures.finished = !progress.refuted;
                }
            }
            if let Some(capture) = nested_capture {
                capture.finish(&proof);
            }
            if proof.focused_discharged() && result.continuation.is_some() {
                result = if arm_end.as_ref().is_some_and(|progress| progress.refuted) {
                    result.refute()
                } else {
                    result.finish()
                };
            }
            Ok(result)
        })?;
        if let Some(reason) = refusal {
            *declined = Some(reason);
            return Ok(None);
        }
        if borrowed {
            if !proof.focused_discharged() && proof.facts().holds_false() {
                proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
                let progress = arm_end.expect("borrowed outcome belongs to an arm");
                progress.refuted = !progress.departures.finished;
            } else if !arm_end.is_some_and(|progress| progress.refuted) {
                return Err(proof.step_error("the split arm is still possible and must restore its resource state before rejoining"));
            }
        }
        finish(proof, unfinished, close_on_end)
    }
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Proves `conclusion` from exactly `premises` by Integer arithmetic,
    /// `arithmetic() using`, which expands to the explicit arithmetic
    /// certificate, and keeps it as a fact.
    pub(in crate::surface::proof) fn have_by_integer_arithmetic(
        &self,
        conclusion: CitedPremise,
        premises: &[CitedPremise],
    ) -> Result<(Proof<'a>, CitedPremise), ClickError> {
        let scope = self.open_have_kernel(conclusion.kernel, conclusion.spelling)?;
        scope
            .driver()
            .apply_cited_arithmetic(premises)?
            .join_cited()
    }

    /// Applies one uint32 lemma and closes the goal with its conclusion.
    pub(in crate::surface::proof) fn close_with_unsigned_lemma(
        &self,
        name: &str,
        arguments: Vec<SyntaxTerm>,
        premise: CitedPremise,
    ) -> Option<Proof<'a>> {
        let driver_proof = self.proof;
        let applied = self
            .apply_cited_planned_theorem(
                TheoremApplication {
                    name: name.to_string(),
                    arguments: arguments.into(),
                },
                &[premise],
            )
            .ok()?;
        // Discharge the focused goal from the lemma's conclusion. Sibling
        // goals in the same loop bundle can remain open.
        if applied.is_complete() || applied.goal() != driver_proof.goal() {
            return Some(applied);
        }
        crate::surface::proof::ProofSearch::try_direct_logical_closure(&(applied))
            .ok()
            .flatten()
    }
}

impl Proof<'_> {
    pub(in crate::surface::proof) fn check_return_arm_contradiction(
        &self,
    ) -> Result<(), ClickError> {
        if self.facts().holds_false() {
            Ok(())
        } else {
            Err(self.step_error("this joining arm has no goal for `close()`; use `finish()` to prove the contract here, or establish `false` to rule out the arm"))
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/driver/scripts.rs");
}
