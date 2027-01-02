//! Explicit logical proofs used to publish selected solver premises.
use super::*;

fn disjunction_spelling(
    proof: &Proof<'_>,
    source: &Proposition,
    surface: &SyntaxProposition,
) -> Result<SyntaxProposition, ClickError> {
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
        let left = disjunction_spelling(proof, left, &left_surface)?;
        let right = disjunction_spelling(proof, right, &right_surface)?;
        return Ok(SyntaxProposition::Or(Box::new(left), Box::new(right)));
    }
    Ok(surface.clone())
}

/// Project the selected fact through every alternative. Each branch owns
/// the corresponding kernel assumption. Only the join needs its spelling
/// in the certificate. A failed arm leaves the parent untouched.
fn close_cases<'a>(
    input: &Proof<'a>,
    source: &Proposition,
    spelling: &SyntaxProposition,
) -> Result<Proof<'a>, ClickError> {
    check_verification_deadline()?;
    let Proposition::Or(left, right) = source else {
        return input.driver().apply_step(ProofStep::CloseByFact);
    };
    let SyntaxProposition::Or(a, b) = spelling else {
        return Err(input.step_error("the selected disjunction needs two explicit alternatives"));
    };
    let (proof, split, ids) = input.split_focused_cases(spelling, source.clone())?;
    let marker = proof.checkpoint();
    let proof = close_cases(&proof.focus_branch(ids[0])?, left, a)?;
    let proof = close_cases(&proof.focus_branch(ids[1])?, right, b)?;
    proof.join_focused_cases(&marker, split, ids, spelling.clone())
}

fn close_by_excluded_middle<'a>(
    input: &Proof<'a>,
    condition: &Proposition,
    spelling: SyntaxProposition,
) -> Result<Proof<'a>, ClickError> {
    let (proof, split, ids) = input.split_focused_if_kernel(condition.clone())?;
    let marker = proof.checkpoint();
    let proof = proof
        .focus_branch(ids[0])?
        .driver()
        .apply_step(ProofStep::CloseByFact)?;
    let proof = proof
        .focus_branch(ids[1])?
        .driver()
        .apply_step(ProofStep::CloseByFact)?;
    proof.join_focused_if(&marker, split, ids, spelling)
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
        // Do not run another search to establish the disjunction or a
        // prerequisite. That could select this same candidate again.
        let publish = |checked: Result<Proof<'a>, ClickError>| {
            let closed = attempt::candidate_outcome(checked)?;
            finish(closed.map(|body| scope.driver().with_checked_body(body)))
        };
        let input = scope.body();
        let direct = super::super::without_implicit_solve(|| {
            input.driver().apply_step(ProofStep::CloseByFact)
        });
        if let Some(proof) = publish(direct)? {
            return Ok(proof);
        }
        let goal = scope
            .goal()
            .expect("a freshly opened have has a proposition");
        // Excluded middle needs no disjunction premise. Split on the
        // already selected left side and check both arms independently.
        if let Proposition::Or(left, _) = goal
            && let Some((condition, _)) = crate::surface::split_case_disjunction(surface)
            && let Some(proof) = publish(super::super::without_implicit_solve(|| {
                close_by_excluded_middle(input, left, condition)
            }))?
        {
            return Ok(proof);
        }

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

            let explicit = disjunction_spelling(search_input, &source, &source_surface)?;
            if let Some(proof) = publish(super::super::without_implicit_solve(|| {
                close_cases(input, &source, &explicit)
            }))? {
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

#[test]
fn nested_selected_cases_reuse_the_disjunction_and_require_every_arm() {
    use crate::kernel::test_terms as t;
    use crate::surface::proof::surface_lowering::count_lowerings;
    let state =
        ExecutionState::new().with_local("n", t::int32_value(t::int32_var(Variable(395771))));
    let states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let surfaces = SurfacePropositionMap::default();
    let available = PureFactList::from_source(&[]);
    let frontier = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("case assumptions"),
        0,
        &available,
        ParameterBinding::default(),
        FixedStateFrame::new(&state, &state, None, &states),
        &surfaces,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    let atom = SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into())),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::IntegerLiteral("1".into()),
    };
    let goal = frontier.lower_surface_goal(&atom, "case goal").unwrap();
    let other = SyntaxProposition::Value(crate::surface::bool_literal(true));
    for last in [&atom, &other] {
        let source = SyntaxProposition::Or(
            Box::new(atom.clone()),
            Box::new(SyntaxProposition::Or(
                Box::new(atom.clone()),
                Box::new(last.clone()),
            )),
        );
        let kernel = frontier.lower_surface_goal(&source, "case source").unwrap();
        let root = Proof::for_fixed_state_goal(
            crate::surface::ClaimId::test("selected disjunction"),
            0,
            std::slice::from_ref(&kernel),
            goal.clone(),
            ParameterBinding::default(),
            &state,
            &state,
            &states,
            &surfaces,
            SpecDefinitions::new(&predicates, &functions),
            &theorems,
            &[],
        );
        let (result, reads) = count_lowerings(|| close_cases(&root, &kernel, &source));
        assert_eq!(reads, 0);
        assert!(root.certificate().steps().is_empty());
        if last == &other {
            assert!(result.is_err());
            continue;
        }
        let checked = result.unwrap();
        assert!(checked.is_complete());
        let certificate = checked.certificate();
        assert!(matches!(certificate.steps(), [ProofStep::Cases { .. }]));
        let replayed = root
            .driver()
            .try_authoritative_linear_script(&certificate.to_proof_tactics())
            .unwrap()
            .unwrap();
        assert!(replayed.is_complete());
    }
}
