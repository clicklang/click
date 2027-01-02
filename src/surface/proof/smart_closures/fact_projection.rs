//! Explicit logical proofs used to publish selected solver premises.
use super::*;

fn disjunction_proof(
    proof: &Proof<'_>,
    source: &Proposition,
    surface: &SyntaxProposition,
) -> Result<(SyntaxProposition, Vec<ProofTactic>), ClickError> {
    if let Proposition::Or(left, right) = source {
        // Keep the selected source's state selectors and comparison types.
        // Compact forms such as sequence membership instead need their
        // semantic alternatives spelled explicitly for `cases`.
        let (left_surface, right_surface) = match crate::surface::split_case_disjunction(surface) {
            Some(children) => children,
            None => {
                let spell = |selected| {
                    proof.spelled_goal_for_search(selected).ok_or_else(|| {
                        proof.step_error(
                            "selected disjunction alternative has no retained Surface spelling",
                        )
                    })
                };
                (spell(left)?, spell(right)?)
            }
        };
        let (left, left_body) = disjunction_proof(proof, left, &left_surface)?;
        let (right, right_body) = disjunction_proof(proof, right, &right_surface)?;
        let surface = SyntaxProposition::Or(Box::new(left), Box::new(right));
        let body = vec![ProofTactic::Cases(ProofCases::from_binary(
            &surface, left_body, right_body,
        ))];
        return Ok((surface, body));
    }
    // The arm introduces its selected alternative. A held opposite
    // publishes false in that arm, so both cases use the checked closer.
    Ok((surface.clone(), vec![ProofTactic::CloseByFact]))
}

/// Split the kernel implication in lockstep with its spelling. The spelling
/// carries any point selector through each generated premise.
fn cited_antecedents(implication: &CitedPremise) -> Option<Vec<CitedPremise>> {
    let (written, _) = crate::surface::proof::driver::fact_application_parts(&implication.spelling);
    let mut rest = &implication.kernel;
    let mut premises = Vec::with_capacity(written.len());
    for spelling in written {
        let Proposition::Implies(guard, next) = rest else {
            return None;
        };
        premises.push(CitedPremise {
            kernel: guard.as_ref().clone(),
            spelling,
        });
        rest = next;
    }
    (!matches!(rest, Proposition::Implies(..))).then_some(premises)
}

fn project_implication<'a>(
    scope: &ProofScope<'a>,
    implication: &CitedPremise,
    premises: &[CitedPremise],
    introduce: bool,
) -> Result<ProofScope<'a>, ClickError> {
    let mut body = scope.body().clone();
    let mut openings = Vec::new();
    while introduce && matches!(body.goal(), Some(Proposition::Implies(..))) {
        let introduced = body.driver().apply_step(ProofStep::Intro)?;
        openings.push((body, introduced.clone()));
        body = introduced;
    }
    body = body
        .driver()
        .apply_cited_fact(implication, Some(premises))?;
    body = body.driver().apply_step(ProofStep::CloseByFact)?;
    for (parent, introduced) in openings.into_iter().rev() {
        body = parent.finish_generated_intro(&introduced, body)?;
    }
    Ok(scope.driver().with_checked_body(body))
}

/// A selected target in this proof, or a new expression whose interpretation
/// is still open (in particular, a goal moved to a past program point).
pub(in crate::surface::proof) enum SelectedFact<'p> {
    Kernel(&'p Proposition, &'p SyntaxProposition),
    Surface(&'p SyntaxProposition),
}

impl<'p> SelectedFact<'p> {
    /// Interpret a new spelling once. A fact already selected in this
    /// scope keeps both its exact proposition and the text for expansion.
    pub(super) fn open<'a>(
        self,
        proof: &Proof<'a>,
    ) -> Result<(ProofScope<'a>, &'p SyntaxProposition), ClickError> {
        let driver = proof.driver();
        match self {
            Self::Kernel(kernel, spelling) => Ok((
                driver.open_have_kernel(kernel.clone(), spelling.clone())?,
                spelling,
            )),
            Self::Surface(spelling) => Ok((driver.open_have(spelling.clone())?, spelling)),
        }
    }
}

impl<'p> From<&'p SyntaxProposition> for SelectedFact<'p> {
    fn from(spelling: &'p SyntaxProposition) -> Self {
        Self::Surface(spelling)
    }
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Establish one selected fact through ordinary explicit proof syntax.
    /// A failed candidate leaves the immutable input untouched. Candidates
    /// are direct closure, one implication application, or cases with checked
    /// leaves. Each runs under the current work budget without recursive solve.
    pub(super) fn publish_selected_fact(
        search_input: &Proof<'a>,
        target: &CitedPremise,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("publish_selected_fact");

        // Each candidate uses this exact claim, including its read points.
        // Only the certificate and diagnostics need its spelling.
        let surface = &target.spelling;
        let scope = search_input
            .driver()
            .open_have_kernel(target.kernel.clone(), surface.clone())?;
        let finish = |closed: Option<ProofScope<'a>>| -> Result<Option<Proof<'a>>, ClickError> {
            let Some(closed) = closed else {
                return Ok(None);
            };
            let Some(added) = attempt::candidate_outcome(closed.join())? else {
                return Ok(None);
            };
            // Close an outer goal established by the selected fact.
            // Retain an ordinary explicit closer for that case.
            if added
                .goal()
                .is_some_and(|goal| added.facts().contains(goal))
                && let Some(closed) =
                    attempt::candidate_outcome(added.driver().apply_step(ProofStep::CloseByFact))?
            {
                return Ok(Some(closed));
            }
            Ok(Some(added))
        };
        let publish = |body: Vec<ProofTactic>| -> Result<Option<Proof<'a>>, ClickError> {
            // A candidate never nests a solve: neither for the selected
            // fact's own lowering requirements, which must already be
            // available facts, nor for its script's leaves, which the
            // script's own closers check. A `cases` whose disjunction its
            // lowering does not find is refused rather than searched for,
            // which would select this source again. A nested solve for a
            // restated source's requirement runs these strategies again,
            // anchored publish included, and can spend a whole smart budget.
            let closed = super::super::without_implicit_solve(|| {
                if matches!(body.as_slice(), [ProofTactic::CloseByFact]) {
                    attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))
                } else {
                    Ok(attempt::candidate_outcome(
                        scope.driver().try_authoritative_linear_script(&body),
                    )?
                    .flatten())
                }
            })?;
            finish(closed)
        };
        if let Some(proof) = publish(vec![ProofTactic::CloseByFact])? {
            return Ok(proof);
        }
        // Excluded middle needs no disjunction premise. An ordinary `if`
        // proves it from its two checked assumptions, whereas `cases`
        // requires the disjunction to have been established already.
        if let Some((left, _)) = crate::surface::split_case_disjunction(surface)
            && let Some(proof) = publish(vec![ProofTactic::If(ProofIf {
                condition: left,
                ensuring: None,
                then_tactics: vec![ProofTactic::CloseByFact],
                else_tactics: vec![ProofTactic::CloseByFact],
            })])?
        {
            return Ok(proof);
        }
        let goal = scope
            .goal()
            .expect("a freshly opened have has a proposition");

        for source in crate::kernel::search::implication_candidates(search_input.facts(), goal) {
            check_verification_deadline()?;
            let fact = search_input
                .spelled_goal_for_search(&source)
                .ok_or_else(|| {
                    search_input.step_error("selected implication has no retained Surface spelling")
                })?;
            let implication = CitedPremise {
                kernel: source,
                spelling: fact,
            };
            let Some(premises) = cited_antecedents(&implication) else {
                continue;
            };
            // First check the application in this scope. A partial conclusion
            // can also be proved by introducing its remaining antecedents.
            let apply = |introduce: bool| {
                let closed = super::super::without_implicit_solve(|| {
                    attempt::candidate_outcome(project_implication(
                        &scope,
                        &implication,
                        &premises,
                        introduce,
                    ))
                })?;
                finish(closed)
            };
            if let Some(proof) = apply(false)? {
                return Ok(proof);
            }
            if matches!(goal, Proposition::Implies(..))
                && let Some(proof) = apply(true)?
            {
                return Ok(proof);
            }
        }
        for source in crate::kernel::search::connected_disjunction_candidates(
            search_input.facts().assumptions(),
            goal,
        ) {
            check_verification_deadline()?;

            let source_surface =
                search_input
                    .spelled_goal_for_search(&source)
                    .ok_or_else(|| {
                        search_input
                            .step_error("selected disjunction has no retained Surface spelling")
                    })?;

            let (_, body) = disjunction_proof(search_input, &source, &source_surface)?;
            if let Some(proof) = publish(body)? {
                return Ok(proof);
            }
        }
        Err(search_input.step_error(format!(
            "could not establish selected fact with known, implication application, or cases: {}",
            crate::surface::printing::source_click_proposition(surface),
        )))
    }
}

/// A miss reaches both the implication and disjunction indices. Neither
/// lookup needs to reconstruct the target from the text of the have.
#[test]
fn selected_fact_uses_the_open_goal_for_all_attempts() {
    use crate::surface::proof::surface_lowering::count_lowerings;
    let state = ExecutionState::new();
    let states = RecordedStates::new();
    let surfaces = SurfacePropositionMap::default();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let kernel = Proposition::condition_is(StoredConditionTerm::constant(false), true);
    let spelling = SyntaxProposition::Value(crate::surface::bool_literal(false));
    let root = Proof::for_fixed_state_goal(
        crate::surface::ClaimId::test("selected fact"),
        0,
        &[],
        kernel.clone(),
        ParameterBinding::default(),
        &state,
        &state,
        &states,
        &surfaces,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    let target = CitedPremise { kernel, spelling };
    let (result, lowerings) =
        count_lowerings(|| ProofSearch::publish_selected_fact(&root, &target));
    assert!(result.is_err());
    assert_eq!(lowerings, 0);
    assert!(root.certificate().steps().is_empty());
    // A genuinely new expression still needs its own interpretation.
    let (opened, reads) = count_lowerings(|| SelectedFact::Surface(&target.spelling).open(&root));
    assert!(opened.is_ok());
    assert_eq!(reads, 1);
}

#[test]
fn projecting_an_implication_does_not_reinterpret_its_guard_or_source() {
    use crate::surface::proof::surface_lowering::count_lowerings;
    let state = ExecutionState::new();
    let states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let guard = SyntaxProposition::Value(crate::surface::bool_literal(true));
    let target = SyntaxProposition::Value(crate::surface::bool_literal(false));
    let source = SyntaxProposition::Implies(Box::new(guard.clone()), Box::new(target.clone()));
    let fact = Proposition::Implies(
        Box::new(Proposition::condition_is(
            StoredConditionTerm::constant(true),
            true,
        )),
        Box::new(Proposition::condition_is(
            StoredConditionTerm::constant(false),
            true,
        )),
    );
    let Proposition::Implies(antecedent, conclusion) = &fact else {
        unreachable!()
    };
    let mut surfaces = SurfacePropositionMap::default();
    surfaces.record_lowering(&source, &fact).unwrap();
    let facts = [fact.clone(), antecedent.as_ref().clone()];
    let root = Proof::for_fixed_state_goal(
        crate::surface::ClaimId::test("selected implication"),
        0,
        &facts,
        conclusion.as_ref().clone(),
        ParameterBinding::default(),
        &state,
        &state,
        &states,
        &surfaces,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    // The generic publisher can close this particular implication from
    // scope. Exercise the projection itself so a shorter route cannot
    // bypass the cited guard and source.
    let (checked, lowerings) = count_lowerings(|| {
        let cited = CitedPremise {
            kernel: fact.clone(),
            spelling: source.clone(),
        };
        let guards = cited_antecedents(&cited).unwrap();
        let scope = root
            .driver()
            .open_have_kernel(conclusion.as_ref().clone(), target)
            .unwrap();
        let projected = project_implication(&scope, &cited, &guards, false).unwrap();
        projected
            .join()
            .unwrap()
            .driver()
            .apply_step(ProofStep::CloseByFact)
            .unwrap()
    });
    assert_eq!(lowerings, 0);
    assert!(checked.is_complete());
    let steps = checked.certificate();
    let [ProofStep::Have { proof, .. }, ProofStep::CloseByFact] = steps.steps() else {
        panic!(
            "expected a selected implication projection: {:?}",
            steps.steps()
        );
    };
    assert!(matches!(
        proof.steps(),
        [ProofStep::ApplyFactUsing { fact, premises }, ProofStep::CloseByFact]
        if fact == &source && premises.as_slice() == [guard]
    ));
    let mut replay = root;
    for step in steps.steps() {
        replay = replay.driver().apply_step(step.clone()).unwrap();
    }
    assert!(replay.is_complete());
}
