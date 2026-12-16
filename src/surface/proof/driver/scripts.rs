//! Proof script orchestration; explicit operations remain on Proof.
use super::*;
use crate::surface::proof::driver::ProofDriver;

use crate::kernel::proof::{
    PropositionIdentityKey, proposition_identity_key, proposition_with_canonical_binders,
    propositions_are_alpha_equal,
};
use std::collections::{HashMap, VecDeque};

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

// Measure each returned arm from the split, before its assumption was
// added. A sole survivor can export that assumption to the continuation.
struct ReturnedArm<'p, 'a> {
    common: &'p mut ReturnJoinFacts,
    root: &'p Proof<'a>,
    assumption: Option<&'p SyntaxProposition>,
}

// A discharged goal need not mean an impossible path. Once a nested
// arm proves the goal normally, later facts no longer cover every case.
struct ArmProgress<'a> {
    end: Proof<'a>,
    proved: bool,
    refuted: bool,
}

impl<'a> ArmProgress<'a> {
    fn new(entry: &Proof<'a>) -> Self {
        Self {
            end: entry.clone(),
            proved: false,
            refuted: false,
        }
    }
}

#[derive(Default)]
struct Partition {
    proved: bool,
}

impl ReturnJoinFacts {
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
        case: Option<&SyntaxProposition>,
    ) -> Result<(), ClickError> {
        if end.facts().holds_false() {
            return Ok(());
        }
        let delta = end
            .facts()
            .introduced_since(entry.facts())
            .ok_or_else(|| entry.step_error("return join arm has a different fact lineage"))?;
        let case = case.and_then(|surface| {
            entry
                .lower_proposition_spelling(surface)
                .ok()
                .map(|fact| (surface, fact))
        });
        let spelling = |fact: &Proposition| {
            end.context_surface_propositions()
                .and_then(|sources| sources.recorded_surface(fact))
                .or_else(|| end.local_surface_facts().recorded_surface(fact))
                .cloned()
                .or_else(|| {
                    let (surface, lowered) = case.as_ref()?;
                    propositions_are_alpha_equal(lowered, fact).then(|| (*surface).clone())
                })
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
    written: HashMap<&'source SyntaxProposition, VecDeque<usize>>,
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
        let mut written = HashMap::<_, VecDeque<_>>::new();
        let mut grouped = 0;
        for (index, arm) in arms.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            written
                .entry(&arm.proposition)
                .or_default()
                .push_back(index);
            grouped += usize::from(Self::may_group(parent.fact_spelling(&arm.proposition)));
        }
        Self {
            parent,
            arms,
            written,
            lowered: None,
            used: vec![false; arms.len()],
            grouped,
            label_errors: Vec::new(),
        }
    }

    fn take(
        &mut self,
        proof: &Proof<'a>,
        goal: &Proposition,
    ) -> Option<(usize, &'source ProofAllArm)> {
        let written = proof.surface_goal().and_then(|surface| {
            let candidates = self.written.get_mut(surface)?;
            while candidates.front().is_some_and(|&index| self.used[index]) {
                candidates.pop_front();
            }
            candidates.pop_front()
        });
        let index = written.or_else(|| self.take_lowered(goal))?;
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
                    // A later exact written match may need no lowering.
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

impl<'a> ProofScope<'a> {
    pub(in crate::surface::proof) fn check_return_interface(
        self,
        have: &ProofHave,
        assertions: &[ProofAssertion],
    ) -> Result<Proof<'a>, ClickError> {
        let SourceProof::Script(script) = &have.proof else {
            unreachable!("a fact interface always has a case script");
        };
        let mut common = ReturnJoinFacts::default();
        let body = self
            .body()
            .driver()
            .run_return_interface(script, &mut common)?
            .ok_or_else(|| {
                self.body()
                    .step_error("joining arms did not establish their interface")
            })?;
        self.join_return_interface(body, assertions, common.into_common().collect())
    }
}

#[derive(Default)]
struct PropositionArmFinish<'a> {
    position: Option<usize>,
    // After a partial join, later facts may hold only in the cases that
    // still owe the interface. Keep the last context that covered them all.
    all_cases: Option<Proof<'a>>,
}

struct PropositionArmInterface<'a> {
    assertions: &'a [ProofAssertion],
    goal: SyntaxProposition,
}

impl<'a> PropositionArmInterface<'a> {
    fn new(proof: &Proof<'_>, assertions: &'a [ProofAssertion]) -> Result<Self, ClickError> {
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
        Ok(Self { assertions, goal })
    }

    fn at_join(proof: &Proof<'_>, assertions: &'a [ProofAssertion]) -> Result<Self, ClickError> {
        let interface = Self::new(proof, assertions)?;
        // The assertion can mention only the names at the join. A payload
        // name from one constructor must not be resolved inside that arm.
        proof.lower_proposition_spelling(&interface.goal)?;
        Ok(interface)
    }
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Checks source whose caller has already selected this Proof driver as
    /// the semantic authority. Explicit operation failures propagate instead
    /// of being converted into a compatibility miss; recursive scopes and
    /// branch arms inherit the same rule.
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

    /// Checks an explicit planner candidate without attributing its block
    /// positions to a written source body, then restores the caller's site.
    pub(in crate::surface::proof) fn try_generated_linear_script(
        &self,
        tactics: &[ProofTactic],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .at_source_tactic(usize::MAX)
            .driver()
            .try_authoritative_linear_script(tactics)
            .map(|proof| proof.map(|proof| proof.at_site(driver_proof.site())))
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

    fn run_return_interface(
        &self,
        tactics: &[ProofTactic],
        facts: &mut ReturnJoinFacts,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let sites = (0..tactics.len())
            .map(|index| self.proof.site().at_block_position(index))
            .collect::<Vec<_>>();
        self.run_linear_script(
            tactics,
            &sites,
            &mut None,
            None,
            false,
            true,
            Some(facts),
            None,
            None,
        )
    }

    /// Check a returned arm on the written fact interface. The ordinary
    /// proposition runner stops at the actual finish, leaving the outcome's
    /// contract goal and the remaining source tactics to the outcome driver.
    pub(in crate::surface::proof) fn run_return_interface_arm(
        &self,
        proposition: SyntaxProposition,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
    ) -> Result<(Proof<'a>, Vec<ProofTactic>, usize), ClickError> {
        let (proof, certificate, finish) =
            self.check_interface_arm(proposition, tactics, sites, !implicit_solve_disabled())?;
        Ok((
            proof,
            certificate.to_proof_tactics(),
            finish.unwrap_or(tactics.len()),
        ))
    }

    fn run_proposition_arm(
        &self,
        body: &[ProofTactic],
        sites: &[ProofStepSite],
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
        returned: Option<ReturnedArm<'_, 'a>>,
        partition: &mut Partition,
    ) -> Result<Proof<'a>, ClickError> {
        let mut progress = ArmProgress::new(self.proof);
        if let Some(returned) = returned {
            // A deferred outcome split checks a shared fact interface. Capture
            // the last open context, even when the arm closes it explicitly.
            let mut pending = None;
            let done = self.run_linear_script(
                body,
                sites,
                &mut None,
                Some(&mut pending),
                implicit_tail,
                false,
                None,
                Some(&mut progress),
                None,
            )?;
            let done = match (done, pending) {
                (Some(proof), _) => proof,
                (_, Some(proof)) => {
                    if !progress.proved {
                        progress.end = proof.clone();
                        progress.refuted = proof.facts().holds_false();
                    }
                    proof
                        .driver()
                        .apply_step(ProofStep::CloseByFact)
                        .map_err(|error| {
                            error.with_context(
                                "return arm did not establish fact required by its interface",
                            )
                        })?
                }
                _ => {
                    return Err(self
                        .proof
                        .step_error("return arm did not establish its interface"));
                }
            };
            if !progress.refuted {
                partition.proved = true;
                returned.common.include_with_case(
                    returned.root,
                    &progress.end,
                    returned.assumption,
                )?;
            }
            return Ok(done);
        }
        if matches!(body.first(), Some(ProofTactic::Finish)) {
            partition.proved = true;
            return self.complete_finishing_proposition_arm(
                &body[1..],
                &sites[1..],
                implicit_tail,
                &sites[0],
            );
        }
        if let Some(interface) = interface {
            return self.run_proposition_interface_arm(
                body,
                sites,
                implicit_tail,
                interface,
                partition,
            );
        }
        if body.is_empty() {
            return Ok(self.proof.clone());
        }
        let mut awaiting_join = None;
        let mut finish_at = PropositionArmFinish::default();
        let done = self.run_linear_script(
            body,
            sites,
            &mut None,
            Some(&mut awaiting_join),
            implicit_tail,
            false,
            None,
            Some(&mut progress),
            Some(&mut finish_at),
        )?;
        let proof = done.or(awaiting_join).ok_or_else(|| {
            self.proof
                .step_error("proposition arm did not complete its proof")
        })?;
        partition.proved |= progress.proved || finish_at.position.is_some();
        match finish_at.position {
            Some(index) => proof.driver().complete_finishing_proposition_arm(
                &body[index + 1..],
                &sites[index + 1..],
                implicit_tail,
                &sites[index],
            ),
            None => Ok(proof),
        }
    }

    fn complete_finishing_proposition_arm(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        implicit_tail: bool,
        site: &ProofStepSite,
    ) -> Result<Proof<'a>, ClickError> {
        let proof = self.proof.at_site(site).retain_proposition_arm_finish();
        proof
            .driver()
            .run_linear_script(
                tactics,
                sites,
                &mut None,
                None,
                implicit_tail,
                true,
                None,
                None,
                None,
            )?
            .ok_or_else(|| {
                proof.step_error("finishing arm did not prove the enclosing proposition")
            })
    }

    fn run_proposition_interface_arm(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        implicit_tail: bool,
        interface: &PropositionArmInterface<'_>,
        partition: &mut Partition,
    ) -> Result<Proof<'a>, ClickError> {
        let (proof, _, finish) =
            self.check_interface_arm(interface.goal.clone(), tactics, sites, implicit_tail)?;
        let Some(index) = finish else {
            return proof.retire_refuted_interface();
        };
        partition.proved = true;
        proof.driver().complete_finishing_proposition_arm(
            &tactics[index + 1..],
            &sites[index + 1..],
            implicit_tail,
            &sites[index],
        )
    }

    fn check_interface_arm(
        &self,
        proposition: SyntaxProposition,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        implicit_tail: bool,
    ) -> Result<(Proof<'a>, ProofCertificate, Option<usize>), ClickError> {
        let scope = self.open_have(proposition)?;
        let entry = scope.body();
        let marker = entry.checkpoint();
        let mut end = ArmProgress::new(entry);
        let mut pending = None;
        let mut finish_at = PropositionArmFinish::default();
        let completed = entry.driver().run_linear_script(
            tactics,
            sites,
            &mut None,
            Some(&mut pending),
            implicit_tail,
            false,
            None,
            Some(&mut end),
            Some(&mut finish_at),
        )?;
        if let Some(proof) = &pending
            && proof.arm_context_covers_all_cases()
        {
            finish_at.all_cases = Some(proof.clone());
        }
        let all_cases = finish_at.all_cases.as_ref().unwrap_or(entry);
        if let Some(index) = finish_at.position {
            let prefix = completed.as_ref().or(pending.as_ref()).ok_or_else(|| {
                self.proof
                    .step_error("could not check this arm up to `finish()`")
            })?;
            let checked = prefix.certificate_since(&marker)?;
            let resumed =
                scope.finish_proposition_interface_arm(all_cases, prefix, completed.is_some())?;
            return Ok((resumed, checked, Some(index)));
        }
        let completed = match (completed, pending) {
            (Some(proof), _) => proof,
            (_, Some(proof)) => proof.driver().apply_close()?,
            _ => {
                return Err(self
                    .proof
                    .step_error("joining arm did not establish its interface"));
            }
        };
        let checked = completed.certificate_since(&marker)?;
        let mut common = ReturnJoinFacts::default();
        common.include(entry, all_cases)?;
        let mut shared = common.into_common().collect::<Vec<_>>();
        // A proof of the interface alone says nothing about reachability.
        // Only a checked contradiction covering the entire arm can cross
        // this scope as false, including a refutation by exhaustive cases.
        if end.refuted {
            let falsehood = SyntaxProposition::Value(crate::surface::bool_literal(false));
            shared.push((entry.lower_proposition_spelling(&falsehood)?, falsehood));
        }
        let resumed = scope.join_proposition_interface_arm(completed, shared)?;
        Ok((resumed, checked, None))
    }

    fn run_joining_proposition_cases(
        &self,
        arms: &[ProofCaseArm],
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
        mut returned: Option<&mut ReturnJoinFacts>,
        partition: &mut Partition,
    ) -> Result<Proof<'a>, ClickError> {
        let (last, leading) = arms
            .split_last()
            .expect("a case split has at least two arms");
        let leading_case = crate::surface::case_arms_disjunction(leading);
        let disjunction = SyntaxProposition::Or(
            Box::new(leading_case.clone()),
            Box::new(last.assumption().clone()),
        );
        let prepared = self.prove_cases_disjunction(&disjunction)?;
        let (split_proof, split, ids) = prepared.split_focused_cases(disjunction.clone())?;
        let marker = split_proof.checkpoint();
        let run_leaf = |proof: Proof<'a>,
                        index: usize,
                        arm: &ProofCaseArm,
                        facts: Option<&mut ReturnJoinFacts>,
                        partition: &mut Partition| {
            let body = arm.tactics();
            let name = if arms.len() == 2 {
                ["left", "right"][index]
            } else {
                "case"
            };
            let locations = (0..body.len())
                .map(|slot| site.in_arm(index, name, slot))
                .collect::<Vec<_>>();
            proof.driver().run_proposition_arm(
                body,
                &locations,
                implicit_tail,
                interface,
                facts.map(|common| ReturnedArm {
                    common,
                    root: &prepared,
                    assumption: Some(arm.assumption()),
                }),
                partition,
            )
        };
        let left = split_proof.focus_branch(ids[0])?;
        let left = match leading {
            [first] => run_leaf(left, 0, first, returned.as_deref_mut(), partition)?,
            _ => left.driver().run_joining_proposition_cases(
                leading,
                site,
                implicit_tail,
                interface,
                returned.as_deref_mut(),
                partition,
            )?,
        };
        let right = left
            .focus_branch(ids[1])?
            .restore_branch_local_scope_from(&split_proof);
        let right = run_leaf(right, arms.len() - 1, last, returned, partition)?;
        let mut shared = ReturnJoinFacts::default();
        if !left.focused_discharged() {
            shared.include_with_case(&prepared, &left, Some(&leading_case))?;
        }
        if !right.focused_discharged() {
            shared.include_with_case(&prepared, &right, Some(last.assumption()))?;
        }
        right.join_proposition_branch(
            &prepared,
            &marker,
            split,
            ids,
            shared.into_common(),
            |left, right| ProofStep::Cases {
                disjunction,
                ensuring: interface.map(|interface| interface.assertions.to_vec()),
                left_proof: Box::new(left),
                right_proof: Box::new(right),
            },
        )
    }

    fn run_joining_pure_match(
        &self,
        root: &Proof<'a>,
        plan: &super::proof_object::PureMatchPlan,
        source: &ProofMatch,
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
        mut returned: Option<&mut ReturnJoinFacts>,
        partition: &mut Partition,
    ) -> Result<Proof<'a>, ClickError> {
        let branches = plan.joining_arms();
        let marker = self.proof.checkpoint();
        let mut entered = self.proof.clone();
        let mut common = ReturnJoinFacts::default();
        let mut certificates = Vec::with_capacity(branches.len());
        let mut trace = root.new_pure_match_trace(source);
        for (index, (pattern, &branch)) in source.arms.iter().zip(branches).enumerate() {
            let (arm, equation) = entered
                .focus_branch(branch)?
                .restore_branch_local_scope_from(root)
                .enter_pure_match_case(plan, index)?;
            let arm_marker = arm.checkpoint();
            let sites = (0..pattern.tactics.len())
                .map(|slot| site.in_arm(index, "case", slot))
                .collect::<Vec<_>>();
            let case = equation.as_ref().and_then(|equation| {
                Proof::nullary_match_case_spelling(&source.scrutinee, pattern, equation)
            });
            entered = arm.driver().run_proposition_arm(
                &pattern.tactics,
                &sites,
                implicit_tail,
                interface,
                returned.as_deref_mut().map(|common| ReturnedArm {
                    common,
                    root,
                    assumption: case.as_ref(),
                }),
                partition,
            )?;
            certificates.push(entered.certificate_since(&arm_marker)?);
            if let Some(trace) = &mut trace {
                let equation = equation
                    .as_ref()
                    .expect("traced constructor case checked its equation");
                trace.arms[index] =
                    Some(entered.pure_match_arm_trace(&arm, &arm_marker, source, index, equation));
            }
            if !entered.focused_discharged() {
                common.include_with_case(root, &entered, case.as_ref())?;
            }
        }
        entered
            .join_pure_match_arms(plan, root, common.into_common())?
            .finish_execution_match(&marker, source, certificates, trace)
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
        if !at_root && let Some((index, arm)) = arms.take(proof, goal) {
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
                        crate::kernel::search::ProofSearch::try_solve_closure(self.proof)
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
        mut common: Option<&mut ReturnJoinFacts>,
        mut arm_end: Option<&mut ArmProgress<'a>>,
        mut finish_at: Option<&mut PropositionArmFinish<'a>>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        debug_assert_eq!(tactics.len(), sites.len());
        let solve = |proof: &Proof<'a>| {
            crate::surface::proof_diagnostics::capture_check_observations(|| {
                crate::kernel::search::ProofSearch::try_solve_closure(proof)
            })
        };
        let finish = |proof: Proof<'a>, unfinished: Option<&mut Option<Proof<'a>>>| {
            if proof.focused_discharged() {
                Ok(Some(proof))
            } else if implicit_tail && close_on_end {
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
        let pure_source = matches!(driver_proof.context.as_ref(), ProofContext::Pure(_));
        if tactics.is_empty() && !implicit_tail && arm_end.is_none() {
            *declined = Some(LinearScriptDecline::Shape);
            return Ok(None);
        }
        let mut proof = driver_proof.clone();
        let mut borrowed = false;
        for (index, tactic) in tactics.iter().enumerate() {
            proof = proof.at_site(&sites[index]);
            if let Some(arm) = finish_at.as_deref_mut() {
                if arm_end.is_some() && proof.arm_context_covers_all_cases() {
                    arm.all_cases = Some(proof.clone());
                }
                if matches!(tactic, ProofTactic::Finish) {
                    if borrowed {
                        return Err(
                            proof.step_error("a resource refutation cannot leave through finish()")
                        );
                    }
                    arm.position = Some(index);
                    return finish(proof, unfinished);
                }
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
            if proof.focused_discharged() {
                let closer = index
                    .checked_sub(1)
                    .and_then(|previous| tactics.get(previous))
                    .map_or("an earlier tactic".to_string(), |closer| {
                        format!("`{}`", tactic_name(closer))
                    });
                let name = tactic_name(tactic);
                return Err(proof.step_error(format!(
                    "`{name}` follows a goal-closing tactic: {closer} already closed this goal",
                )));
            }
            // Save the last open context. A closer may refine its own goal
            // under additional assumptions, which belong to that proof only.
            if let Some(progress) = arm_end.as_deref_mut()
                && !progress.proved
            {
                progress.end = proof.clone();
            }
            let mut partition = Partition::default();
            let split = matches!(
                tactic,
                ProofTactic::If(_) | ProofTactic::Cases(_) | ProofTactic::Match(_)
            );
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
                            crate::kernel::search::ProofSearch::try_deduce(
                                &(proof),
                                &deduce.premises,
                            )
                        });
                    check_verification_deadline()?;
                    let Some(closed) = selected else {
                        // Preserve arithmetic's own refusal alongside theorem
                        // discovery: it says why the listed
                        // premises fall short, as `arithmetic() using`
                        // reported it.
                        let arithmetic = match proof
                            .driver()
                            .apply_step(ProofStep::ArithmeticUsing(deduce.premises.clone()))
                        {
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
                                *declined = Some(LinearScriptDecline::UnsuccessfulSearch(index));
                                return Ok(None);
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
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
                    };
                    proof = selected.join()?;
                }
                ProofTactic::If(proof_if) => {
                    let interface = proof_if
                        .ensuring
                        .as_deref()
                        .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                        .transpose()?;
                    let (split_proof, split, ids) =
                        proof.split_focused_if(proof_if.condition.clone())?;
                    let marker = split_proof.checkpoint();
                    let mut entered = split_proof.clone();
                    use crate::surface::proof::driver::branching::{ArmResult, interpret_arms};
                    let negated = SyntaxProposition::Not(Box::new(proof_if.condition.clone()));
                    let result = interpret_arms(
                        [
                            ("then", &proof_if.then_tactics, &proof_if.condition),
                            ("else", &proof_if.else_tactics, &negated),
                        ]
                        .into_iter()
                        .enumerate(),
                        |(arm, (name, body, condition))| {
                            let locations = (0..body.len())
                                .map(|slot| sites[index].in_arm(arm, name, slot))
                                .collect::<Vec<_>>();
                            entered = entered
                                .focus_branch(ids[arm])?
                                .restore_branch_local_scope_from(&split_proof)
                                .driver()
                                .run_proposition_arm(
                                    body,
                                    &locations,
                                    implicit_tail,
                                    interface.as_ref(),
                                    common.as_deref_mut().map(|common| ReturnedArm {
                                        common,
                                        root: &proof,
                                        assumption: Some(condition),
                                    }),
                                    &mut partition,
                                )?;
                            let mut facts = ReturnJoinFacts::default();
                            let result = if entered.focused_discharged() {
                                ArmResult::continuing(facts, ()).finish()
                            } else if entered.facts().holds_false() {
                                ArmResult::continuing(facts, ()).refute()
                            } else {
                                facts.include_with_case(&proof, &entered, Some(condition))?;
                                ArmResult::continuing(facts, ())
                            };
                            Ok(result)
                        },
                        ReturnJoinFacts::join,
                    )?;
                    let common_facts = result.continuation.unwrap_or_default();
                    proof = entered
                        .join_proposition_branch(
                            &proof,
                            &marker,
                            split,
                            ids,
                            common_facts.into_common(),
                            |left, right| ProofStep::If {
                                condition: proof_if.condition.clone(),
                                ensuring: proof_if.ensuring.clone(),
                                then_proof: Box::new(left),
                                else_proof: Box::new(right),
                            },
                        )?
                        .at_site(&sites[index]);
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
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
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
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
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
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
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
                    proof = prepared
                        .driver()
                        .run_joining_pure_match(
                            &proof,
                            &plan,
                            source,
                            &sites[index],
                            implicit_tail,
                            interface.as_ref(),
                            common.as_deref_mut(),
                            &mut partition,
                        )?
                        .at_site(&sites[index]);
                }
                ProofTactic::Cases(proof_cases) => {
                    let interface = proof_cases
                        .ensuring
                        .as_deref()
                        .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                        .transpose()?;
                    proof = proof
                        .driver()
                        .run_joining_proposition_cases(
                            proof_cases.arms(),
                            &sites[index],
                            implicit_tail,
                            interface.as_ref(),
                            common.as_deref_mut(),
                            &mut partition,
                        )?
                        .at_site(&sites[index]);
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
                            .surface_goal()
                            .map(crate::surface::diagnostics::describe_click_proposition)
                            .map(|goal| format!("have {goal}"))
                            .unwrap_or_else(|| "have (goal unavailable)".to_string());
                        crate::surface::verification::record_sorry_admission(label, String::new());
                        proof = proof.admit_focused_goal_for_sorry()?;
                        continue;
                    }
                    let step = SourceContext::PureGoal
                        .leaf_step(tactic)
                        .ok_or_else(|| proof.unsupported_operation_error(tactic_name(tactic)))?;
                    proof = proof.driver().apply_step(step)?;
                }
            }
            if let Some(progress) = arm_end.as_deref_mut() {
                progress.proved |= partition.proved;
                if proof.focused_discharged() {
                    progress.refuted =
                        !progress.proved && (split || progress.end.facts().holds_false());
                    progress.proved = !progress.refuted;
                }
            }
            if let Some(capture) = nested_capture {
                capture.finish(&proof);
            }
        }

        if borrowed {
            if !proof.focused_discharged() && proof.facts().holds_false() {
                proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
                let progress = arm_end.expect("borrowed outcome belongs to an arm");
                progress.refuted = !progress.proved;
            } else if !arm_end.is_some_and(|progress| progress.refuted) {
                return Err(proof.step_error("the split arm is still possible and must restore its resource state before rejoining"));
            }
        }
        finish(proof, unfinished)
    }
}

impl<'p, 'a> ProofDriver<'p, Proof<'a>> {
    /// Proves `conclusion` from exactly `premises` by Integer arithmetic,
    /// `arithmetic() using`, which expands to the explicit arithmetic
    /// certificate, and keeps it as a fact.
    pub(in crate::surface::proof) fn have_by_integer_arithmetic(
        &self,
        conclusion: SyntaxProposition,
        premises: Vec<SyntaxProposition>,
    ) -> Result<Proof<'a>, ClickError> {
        let driver_proof = self.proof;
        driver_proof
            .driver()
            .apply_step(super::wide_arithmetic::have(
                conclusion,
                vec![ProofStep::ArithmeticUsing(premises)],
            ))
    }

    /// Applies one uint32 lemma and closes the goal with its conclusion.
    pub(in crate::surface::proof) fn close_with_unsigned_lemma(
        &self,
        name: &str,
        arguments: Vec<SyntaxTerm>,
        premise: SyntaxProposition,
    ) -> Option<Proof<'a>> {
        let driver_proof = self.proof;
        let applied = driver_proof
            .driver()
            .apply_step(ProofStep::ApplyPlannedTheorem {
                application: TheoremApplication {
                    name: name.to_string(),
                    arguments,
                },
                premises: vec![premise],
            })
            .ok()?;
        // Discharge the focused goal from the lemma's conclusion. Sibling
        // goals in the same loop bundle can remain open.
        if applied.is_complete() || applied.goal() != driver_proof.goal() {
            return Some(applied);
        }
        crate::kernel::search::ProofSearch::try_direct_logical_closure(&(applied))
            .ok()
            .flatten()
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/driver/scripts.rs");
}

impl Proof<'_> {
    pub(in crate::surface::proof) fn check_return_arm_contradiction(
        &self,
    ) -> Result<(), ClickError> {
        if self.facts().holds_false() {
            Ok(())
        } else {
            Err(self.step_error("this joining arm has no goal for `close()` because the split arm is still possible; use `finish()` to prove the contract here, or establish `false` to rule out the arm"))
        }
    }
}
