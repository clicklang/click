//! Proof script orchestration; explicit operations remain on Proof.
use super::*;
use crate::surface::proof::driver::ProofDriver;

use crate::kernel::proof::{
    PropositionIdentityKey, proposition_identity_key, proposition_with_canonical_binders,
    propositions_are_alpha_equal,
};
use std::collections::{HashMap, VecDeque};

fn fact_only_proposition_arm(body: &[ProofTactic]) -> bool {
    body.iter().all(|tactic| {
        matches!(
            tactic,
            ProofTactic::Have(_) | ProofTactic::ApplyFact(_) | ProofTactic::ApplyTheorem(_)
        )
    })
}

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

impl ReturnJoinFacts {
    pub(in crate::surface::proof) fn include(
        &mut self,
        entry: &Proof<'_>,
        end: &Proof<'_>,
    ) -> Result<(), ClickError> {
        self.include_with_case(entry, end, None)
    }

    fn include_with_case(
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
            end.premise_surface_facts()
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
    fn new(parent: &'proof Proof<'a>, arms: &'source [ProofAllArm]) -> Self {
        let mut written = HashMap::<_, VecDeque<_>>::new();
        let mut grouped = 0;
        for (index, arm) in arms.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            written
                .entry(&arm.proposition)
                .or_default()
                .push_back(index);
            grouped += usize::from(matches!(
                parent.fact_spelling(&arm.proposition),
                SyntaxProposition::And(..)
            ));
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
        self.grouped -= usize::from(matches!(
            self.parent.fact_spelling(&arm.proposition),
            SyntaxProposition::And(..)
        ));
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
        self.check_join_interface(have, assertions, false)
    }

    fn check_join_interface(
        self,
        have: &ProofHave,
        assertions: &[ProofAssertion],
        implicit_tail: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let SourceProof::Script(script) = &have.proof else {
            unreachable!("a fact interface always has a case script");
        };
        let mut common = ReturnJoinFacts::default();
        let body = self
            .body()
            .driver()
            .run_return_interface(script, &mut common, implicit_tail)?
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
    /// Check a logical join by proving its interface in the constructor or
    /// proposition arms, then publish just the facts shared by those arms.
    fn check_logical_interface(
        &self,
        split: ProofTactic,
        assertions: &[ProofAssertion],
        implicit_tail: bool,
    ) -> Result<Proof<'a>, ClickError> {
        let proposition = PropositionArmInterface::new(self.proof, assertions)?.goal;
        let have = ProofHave {
            name: None,
            proposition,
            proof: SourceProof::Script(vec![split]),
        };
        self.open_have(have.proposition.clone())?
            .check_join_interface(&have, assertions, implicit_tail)
    }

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

    /// The linear script runner. `sites[index]` is where `tactics[index]`
    /// was written. A proof `if` or `cases` arm is checked together with the
    /// tactics after it, so its script joins the arm's own tactics, addressed
    /// inside that arm, to the continuation, which keeps the addresses it has
    /// in the enclosing block: every written tactic reports its own source
    /// position however many arms check it.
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
        implicit_tail: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let sites = (0..tactics.len())
            .map(|index| self.proof.site().at_block_position(index))
            .collect::<Vec<_>>();
        self.run_linear_script(
            tactics,
            &sites,
            &mut None,
            None,
            implicit_tail,
            true,
            Some(facts),
            None,
            None,
        )
    }

    fn run_return_arm(
        &self,
        tactics: &[ProofTactic],
        sites: &[ProofStepSite],
        unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
        common: Option<&mut ReturnJoinFacts>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let Some(common) = common else {
            return self.run_addressed_linear_script(
                tactics,
                sites,
                &mut None,
                unfinished,
                implicit_tail,
            );
        };
        let mut end = self.proof.clone();
        let done = self.run_linear_script(
            tactics,
            sites,
            &mut None,
            unfinished,
            implicit_tail,
            true,
            None,
            Some(&mut end),
            None,
        )?;
        if done.is_some() {
            common.include(self.proof, &end)?;
        }
        Ok(done)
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
    ) -> Result<Proof<'a>, ClickError> {
        if matches!(body.first(), Some(ProofTactic::Finish)) {
            return self.complete_finishing_proposition_arm(
                &body[1..],
                &sites[1..],
                implicit_tail,
                &sites[0],
            );
        }
        if let Some(interface) = interface {
            return self.run_proposition_interface_arm(body, sites, implicit_tail, interface);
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
            None,
            Some(&mut finish_at),
        )?;
        let proof = done.or(awaiting_join).ok_or_else(|| {
            self.proof
                .step_error("proposition arm did not complete its proof")
        })?;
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
    ) -> Result<Proof<'a>, ClickError> {
        let (proof, _, finish) =
            self.check_interface_arm(interface.goal.clone(), tactics, sites, implicit_tail)?;
        let Some(index) = finish else {
            return Ok(proof);
        };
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
        let mut body = tactics.to_vec();
        body.push(ProofTactic::Close);
        let mut locations = sites.to_vec();
        locations.push(
            sites
                .last()
                .cloned()
                .unwrap_or_else(|| self.proof.site().clone()),
        );
        let mut end = entry.clone();
        let mut pending = None;
        let mut finish_at = PropositionArmFinish::default();
        let completed = entry.driver().run_linear_script(
            &body,
            &locations,
            &mut None,
            Some(&mut pending),
            implicit_tail,
            false,
            None,
            Some(&mut end),
            Some(&mut finish_at),
        )?;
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
        let completed = completed.ok_or_else(|| {
            self.proof
                .step_error("joining arm did not establish its interface")
        })?;
        let checked = completed.certificate_since(&marker)?;
        let mut common = ReturnJoinFacts::default();
        common.include(entry, all_cases)?;
        let resumed =
            scope.join_proposition_interface_arm(completed, common.into_common().collect())?;
        Ok((resumed, checked, None))
    }

    fn run_joining_proposition_cases(
        &self,
        arms: &[ProofCaseArm],
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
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
        let run_leaf = |proof: Proof<'a>, index: usize, arm: &ProofCaseArm| {
            let body = arm.tactics();
            let name = if arms.len() == 2 {
                ["left", "right"][index]
            } else {
                "case"
            };
            let locations = (0..body.len())
                .map(|slot| site.in_arm(index, name, slot))
                .collect::<Vec<_>>();
            proof
                .driver()
                .run_proposition_arm(body, &locations, implicit_tail, interface)
        };
        let left = split_proof.focus_branch(ids[0])?;
        let left = match leading {
            [first] => run_leaf(left, 0, first)?,
            _ => left.driver().run_joining_proposition_cases(
                leading,
                site,
                implicit_tail,
                interface,
            )?,
        };
        let right = left
            .focus_branch(ids[1])?
            .restore_branch_local_scope_from(&split_proof);
        let right = run_leaf(right, arms.len() - 1, last)?;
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

    /// Runs the arms of one `cases` to completion. The kernel splits a
    /// disjunction in two, so more than two arms split the leading arms'
    /// disjunction against the last arm and recurse into the leading branch;
    /// each arm still runs at the sites of its own source block.
    fn run_case_arms(
        &self,
        arms: &[CaseArmScript<'_>],
        mut unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
        mut common: Option<&mut ReturnJoinFacts>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        let (last, leading) = arms.split_last().expect("`cases` has arms");
        let disjunction = leading.iter().skip(1).fold(
            leading
                .first()
                .expect("`cases` has at least two arms")
                .assumption
                .clone(),
            |disjunction, arm| {
                SyntaxProposition::Or(Box::new(disjunction), Box::new(arm.assumption.clone()))
            },
        );
        let disjunction =
            SyntaxProposition::Or(Box::new(disjunction), Box::new(last.assumption.clone()));
        let prepared = driver_proof
            .driver()
            .prove_cases_disjunction(&disjunction)?;
        let (split_proof, split, ids) = prepared.split_focused_cases(disjunction.clone())?;
        let marker = split_proof.checkpoint();
        let leading_branch = split_proof.focus_branch(ids[0])?;
        let leading_done = match leading {
            [only] => leading_branch.driver().run_return_arm(
                &only.tactics,
                &only.sites,
                unfinished.as_deref_mut(),
                implicit_tail,
                common.as_deref_mut(),
            )?,
            _ => leading_branch.driver().run_case_arms(
                leading,
                unfinished.as_deref_mut(),
                implicit_tail,
                common.as_deref_mut(),
            )?,
        };
        let Some(leading_done) = leading_done else {
            return Ok(None);
        };
        let Some(all_done) = leading_done
            .restore_induction_scope_from(&split_proof)
            .focus_branch(ids[1])?
            .driver()
            .run_return_arm(
                &last.tactics,
                &last.sites,
                unfinished,
                implicit_tail,
                common,
            )?
        else {
            return Ok(None);
        };
        all_done
            .join_focused_cases(&marker, split, ids, disjunction)
            .map(Some)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_pure_match_group(
        &self,
        plan: &super::proof_object::PureMatchPlan,
        source: &ProofMatch,
        indices: &[usize],
        arm_tactics: &[Vec<ProofTactic>],
        arm_sites: &[Vec<ProofStepSite>],
        certificates: &mut Vec<ProofCertificate>,
        trace: &mut Option<crate::surface::proof_trace::TraceMatch>,
        mut unfinished: Option<&mut Option<Proof<'a>>>,
        implicit_tail: bool,
        mut common: Option<&mut ReturnJoinFacts>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        let driver_proof = self.proof;
        if let [index] = indices {
            let (arm, constructor_equation) = driver_proof.enter_pure_match_case(plan, *index)?;
            let marker = arm.checkpoint();
            let written = source.arms[*index].tactics.len()
                - usize::from(script_finish_position(&source.arms[*index].tactics).is_some());
            let mut pending = None;
            let terminal = written == arm_tactics[*index].len();
            let closed = if written == 0 && !(terminal && implicit_tail) {
                Some(arm.clone())
            } else {
                arm.driver().run_return_arm(
                    &arm_tactics[*index][..written],
                    &arm_sites[*index][..written],
                    Some(&mut pending),
                    terminal && implicit_tail,
                    common,
                )?
            };
            let Some(body_done) = closed.or(pending) else {
                return Ok(None);
            };
            let body_done = body_done.leave_pure_match_case(plan, *index)?;
            let done = if written < arm_tactics[*index].len() {
                let Some(done) = body_done.driver().run_addressed_linear_script(
                    &arm_tactics[*index][written..],
                    &arm_sites[*index][written..],
                    &mut None,
                    unfinished,
                    implicit_tail,
                )?
                else {
                    return Ok(None);
                };
                done
            } else if body_done.focused_discharged() {
                body_done
            } else {
                if let Some(unfinished) = unfinished {
                    *unfinished = Some(body_done);
                }
                return Ok(None);
            };
            certificates.push(done.certificate_since(&marker)?);
            if let Some(trace) = trace {
                let equation = constructor_equation
                    .as_ref()
                    .expect("traced match arm retains its constructor equation");
                trace.arms[*index] =
                    Some(done.pure_match_arm_trace(&arm, &marker, source, *index, equation));
            }
            return Ok(Some(done.leave_pure_match_case(plan, *index)?));
        }
        let middle = indices.len() / 2;
        let (split_proof, split, ids) = driver_proof.split_pure_match_group()?;
        let marker = split_proof.checkpoint();
        let Some(left_done) = split_proof
            .focus_branch(ids[0])?
            .driver()
            .run_pure_match_group(
                plan,
                source,
                &indices[..middle],
                arm_tactics,
                arm_sites,
                certificates,
                trace,
                unfinished.as_deref_mut(),
                implicit_tail,
                common.as_deref_mut(),
            )?
        else {
            return Ok(None);
        };
        let Some(done) = left_done
            .restore_induction_scope_from(&split_proof)
            .focus_branch(ids[1])?
            .driver()
            .run_pure_match_group(
                plan,
                source,
                &indices[middle..],
                arm_tactics,
                arm_sites,
                certificates,
                trace,
                unfinished,
                implicit_tail,
                common,
            )?
        else {
            return Ok(None);
        };
        done.join_focused_both(&marker, split, ids).map(Some)
    }

    fn run_joining_pure_match(
        &self,
        root: &Proof<'a>,
        plan: &super::proof_object::PureMatchPlan,
        source: &ProofMatch,
        site: &ProofStepSite,
        implicit_tail: bool,
        interface: Option<&PropositionArmInterface<'_>>,
    ) -> Result<Proof<'a>, ClickError> {
        let branches = plan
            .joining_arms()
            .ok_or_else(|| root.step_error("constructor match lost its join"))?;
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
            entered = arm.driver().run_proposition_arm(
                &pattern.tactics,
                &sites,
                implicit_tail,
                interface,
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
                let case = equation.as_ref().and_then(|equation| {
                    Proof::nullary_match_case_spelling(&source.scrutinee, pattern, equation)
                });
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
        mut arm_end: Option<&mut Proof<'a>>,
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
        let fixed_state_frontier = driver_proof.is_fixed_state_frontier();
        let joining_source = fixed_state_frontier
            || pure_source
            || driver_proof.goal().is_some() && driver_proof.focused_outcome_data().is_some();
        if tactics.is_empty() && !implicit_tail {
            *declined = Some(LinearScriptDecline::Shape);
            return Ok(None);
        }
        let arm_sites = |index: usize, arm: usize, name: &'static str, written: &[ProofTactic]| {
            let finish = script_finish_position(written);
            let continuation = if finish.is_some() {
                &[]
            } else {
                &sites[index + 1..]
            };
            (0..written.len())
                .filter(|position| Some(*position) != finish)
                .map(|position| sites[index].in_arm(arm, name, position))
                .chain(continuation.iter().cloned())
                .collect::<Vec<_>>()
        };

        let mut proof = driver_proof.clone();
        for (index, tactic) in tactics.iter().enumerate() {
            proof = proof.at_site(&sites[index]);
            if let Some(arm) = finish_at.as_deref_mut() {
                if arm_end.is_some() && proof.arm_context_covers_all_cases() {
                    arm.all_cases = Some(proof.clone());
                }
                if matches!(tactic, ProofTactic::Finish) {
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
                // A closer after a step that already discharged the goal
                // asserts the completed judgment without emitting a step.
                // Any other suffix names the tactic that closed the goal.
                if matches!(
                    tactic,
                    ProofTactic::CloseByFact | ProofTactic::Close | ProofTactic::Solve
                ) {
                    // The harmless closer checks nothing: its expansion is
                    // empty.
                    if let Some(capture) = nested_capture {
                        capture.finish(&proof);
                    }
                    continue;
                }
                let closer = index
                    .checked_sub(1)
                    .and_then(|previous| tactics.get(previous))
                    .map_or("an earlier tactic".to_string(), |closer| {
                        format!("`{}`", tactic_name(closer))
                    });
                let name = tactic_name(tactic);
                return Err(proof.step_error(format!(
                    "`{name}` follows a goal-closing tactic: {closer} already closed this goal, so only `close()` may follow it",
                )));
            }
            // Save the last open context. A closer may refine its own goal
            // under additional assumptions, which belong to that proof only.
            if let Some(end) = arm_end.as_deref_mut() {
                *end = proof.clone();
            }
            match tactic {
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
                    proof = proof.driver().apply_close().map_err(|error| {
                        if error.proof_refusal()
                            == Some(crate::surface::ProofRefusal::UnsuccessfulSearch)
                            && tactics[..index].iter().any(|previous| {
                                matches!(previous, ProofTactic::Witness(_) | ProofTactic::Choose(_))
                            })
                        {
                            error.with_context(
                                "checked `close` after witness/choose could not close the remaining witness obligations. Split conjunctions and discharge each definedness condition explicitly",
                            )
                        } else {
                            error
                        }
                    })?;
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
                        if tactics[..index].iter().any(|previous| {
                            matches!(previous, ProofTactic::Witness(_) | ProofTactic::Choose(_))
                        }) {
                            return Err(proof.step_error(
                                "checked `close()` after witness/choose could not close the remaining witness obligations; split conjunctions and discharge each definedness condition explicitly",
                            ).with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch).with_search_failures(search.finish()));
                        }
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
                        if tactics[..index].iter().any(|previous| {
                            matches!(previous, ProofTactic::Witness(_) | ProofTactic::Choose(_))
                        }) {
                            return Err(proof.step_error(
                                "checked `deduce` after witness/choose could not close the remaining witness obligations; split conjunctions and discharge each definedness condition explicitly",
                            ).with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch).with_search_failures(search.finish()));
                        }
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
                    if joining_source && common.is_none() {
                        let interface = proof_if
                            .ensuring
                            .as_deref()
                            .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                            .transpose()?;
                        let (split_proof, split, ids) =
                            proof.split_focused_if(proof_if.condition.clone())?;
                        let marker = split_proof.checkpoint();
                        let mut entered = split_proof.clone();
                        let mut common_facts = ReturnJoinFacts::default();
                        let negated = SyntaxProposition::Not(Box::new(proof_if.condition.clone()));
                        for (arm, (name, body, condition)) in [
                            ("then", &proof_if.then_tactics, &proof_if.condition),
                            ("else", &proof_if.else_tactics, &negated),
                        ]
                        .into_iter()
                        .enumerate()
                        {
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
                                )?;
                            if !entered.focused_discharged() {
                                common_facts.include_with_case(
                                    &proof,
                                    &entered,
                                    Some(condition),
                                )?;
                            }
                        }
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
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    let assertions = proof_if.ensuring.as_deref().or_else(|| {
                        (common.is_none()
                            && fact_only_proposition_arm(&proof_if.then_tactics)
                            && fact_only_proposition_arm(&proof_if.else_tactics))
                        .then_some(&[])
                    });
                    if let Some(assertions) = assertions {
                        if [&proof_if.then_tactics, &proof_if.else_tactics]
                            .iter()
                            .any(|arm| script_finish_position(arm).is_some())
                        {
                            return Err(proof.step_error(
                                "`finish()` in a proposition proof's `ensuring` split is not supported yet",
                            ));
                        }
                        let mut split = proof_if.clone();
                        split.ensuring = None;
                        split.then_tactics.push(ProofTactic::Close);
                        split.else_tactics.push(ProofTactic::Close);
                        proof = proof.driver().check_logical_interface(
                            ProofTactic::If(split),
                            assertions,
                            implicit_tail,
                        )?;
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    let then_tactics =
                        script_arm_with_continuation(&proof_if.then_tactics, &tactics[index + 1..]);
                    let else_tactics =
                        script_arm_with_continuation(&proof_if.else_tactics, &tactics[index + 1..]);
                    let then_sites = arm_sites(index, 0, "then", &proof_if.then_tactics);
                    let else_sites = arm_sites(index, 1, "else", &proof_if.else_tactics);
                    let (split_proof, split, ids) =
                        proof.split_focused_if(proof_if.condition.clone())?;
                    let marker = split_proof.checkpoint();
                    let Some(then_done) =
                        split_proof.focus_branch(ids[0])?.driver().run_return_arm(
                            &then_tactics,
                            &then_sites,
                            unfinished.as_deref_mut(),
                            implicit_tail,
                            common.as_deref_mut(),
                        )?
                    else {
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
                    };
                    let Some(both_done) = then_done
                        .restore_induction_scope_from(&split_proof)
                        .focus_branch(ids[1])?
                        .driver()
                        .run_return_arm(
                            &else_tactics,
                            &else_sites,
                            unfinished.as_deref_mut(),
                            implicit_tail,
                            common.as_deref_mut(),
                        )?
                    else {
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
                    };
                    proof = both_done
                        .join_focused_if(&marker, split, ids, proof_if.condition.clone())?
                        .at_site(&sites[index]);
                    // Both arms checked the tactics after the `if`; a trace
                    // to one of those follows the first arm.
                    proof
                        .note_trace_join_continuation_arm((index + 1 < tactics.len()).then_some(0));
                    return finish(proof, unfinished);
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
                ProofTactic::Match(source)
                    if pure_source
                        || fixed_state_frontier
                        || proof.focused_outcome_data().is_some()
                        || matches!(proof.context.as_ref(), ProofContext::FixedState(context)
                            if context.fixed_state.result.is_some()) =>
                {
                    let joining = joining_source && common.is_none();
                    if joining {
                        let interface = source
                            .ensuring
                            .as_deref()
                            .map(|assertions| PropositionArmInterface::at_join(&proof, assertions))
                            .transpose()?;
                        let mut plain = source.clone();
                        if interface.is_some() {
                            Arc::make_mut(&mut plain).ensuring = None;
                        }
                        let (prepared, plan) = proof.prepare_pure_match(&plain, true)?;
                        proof = prepared
                            .driver()
                            .run_joining_pure_match(
                                &proof,
                                &plan,
                                source,
                                &sites[index],
                                implicit_tail,
                                interface.as_ref(),
                            )?
                            .at_site(&sites[index]);
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    let assertions = source.ensuring.as_deref().or_else(|| {
                        (index + 1 < tactics.len()
                            && common.is_none()
                            && !proof.uses_structural_induction()
                            && source
                                .arms
                                .iter()
                                .all(|arm| fact_only_proposition_arm(&arm.tactics)))
                        .then_some(&[])
                    });
                    if let Some(assertions) = assertions {
                        if source
                            .arms
                            .iter()
                            .any(|arm| script_finish_position(&arm.tactics).is_some())
                        {
                            return Err(proof.step_error(
                                "`finish()` in a proposition proof's `ensuring` split is not supported yet",
                            ));
                        }
                        let mut split = (**source).clone();
                        split.ensuring = None;
                        for arm in &mut split.arms {
                            arm.tactics.push(ProofTactic::Close);
                        }
                        proof = proof.driver().check_logical_interface(
                            ProofTactic::Match(Arc::new(split)),
                            assertions,
                            implicit_tail,
                        )?;
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    let (prepared, plan) = proof.prepare_pure_match(source, false)?;
                    let marker = prepared.checkpoint();
                    let bodies = source
                        .arms
                        .iter()
                        .map(|arm| {
                            script_arm_with_continuation(&arm.tactics, &tactics[index + 1..])
                                .into_owned()
                        })
                        .collect::<Vec<_>>();
                    let addressed = source
                        .arms
                        .iter()
                        .enumerate()
                        .map(|(arm, body)| arm_sites(index, arm, "case", &body.tactics))
                        .collect::<Vec<_>>();
                    let mut certificates = Vec::new();
                    let mut trace = proof.new_pure_match_trace(source);
                    let Some(done) = prepared.driver().run_pure_match_group(
                        &plan,
                        source,
                        &(0..source.arms.len()).collect::<Vec<_>>(),
                        &bodies,
                        &addressed,
                        &mut certificates,
                        &mut trace,
                        unfinished.as_deref_mut(),
                        implicit_tail,
                        common.as_deref_mut(),
                    )?
                    else {
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
                    };
                    proof = done
                        .finish_execution_match(&marker, source, certificates, trace)?
                        .at_site(&sites[index]);
                    proof
                        .note_trace_join_continuation_arm((index + 1 < tactics.len()).then_some(0));
                    return finish(proof, unfinished);
                }
                ProofTactic::Cases(proof_cases) => {
                    if joining_source && common.is_none() {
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
                            )?
                            .at_site(&sites[index]);
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    let assertions = proof_cases.ensuring.as_deref().or_else(|| {
                        (common.is_none()
                            && proof_cases
                                .arms()
                                .iter()
                                .all(|arm| fact_only_proposition_arm(arm.tactics())))
                        .then_some(&[])
                    });
                    if let Some(assertions) = assertions {
                        if proof_cases
                            .arms()
                            .iter()
                            .any(|arm| script_finish_position(arm.tactics()).is_some())
                        {
                            return Err(proof.step_error(
                                "`finish()` in a proposition proof's `ensuring` split is not supported yet",
                            ));
                        }
                        let split = proof_cases
                            .try_map(
                                |assumption| Ok::<_, std::convert::Infallible>(assumption.clone()),
                                |body| {
                                    let mut body = body.to_vec();
                                    body.push(ProofTactic::Close);
                                    Ok(body)
                                },
                            )
                            .expect("cloning proof arms cannot fail")
                            .with_ensuring(None);
                        proof = proof.driver().check_logical_interface(
                            ProofTactic::Cases(split),
                            assertions,
                            implicit_tail,
                        )?;
                        if let Some(capture) = nested_capture {
                            capture.finish(&proof);
                        }
                        continue;
                    }
                    // Each arm runs its own tactics and then the rest of the
                    // script, at the source sites of its own block.
                    let arm_names = if proof_cases.arms().len() == 2 {
                        ["left", "right"].as_slice()
                    } else {
                        ["case"].as_slice()
                    };
                    let arms = proof_cases
                        .arms()
                        .iter()
                        .enumerate()
                        .map(|(arm_index, arm)| CaseArmScript {
                            assumption: arm.assumption(),
                            tactics: script_arm_with_continuation(
                                arm.tactics(),
                                &tactics[index + 1..],
                            ),
                            sites: arm_sites(
                                index,
                                arm_index,
                                arm_names[arm_index.min(arm_names.len() - 1)],
                                arm.tactics(),
                            ),
                        })
                        .collect::<Vec<_>>();
                    let Some(done) = proof.driver().run_case_arms(
                        &arms,
                        unfinished.as_deref_mut(),
                        implicit_tail,
                        common.as_deref_mut(),
                    )?
                    else {
                        *declined = Some(LinearScriptDecline::Step(index));
                        return Ok(None);
                    };
                    proof = done.at_site(&sites[index]);
                    proof
                        .note_trace_join_continuation_arm((index + 1 < tactics.len()).then_some(0));
                    return finish(proof, unfinished);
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
            if let Some(capture) = nested_capture {
                capture.finish(&proof);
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
