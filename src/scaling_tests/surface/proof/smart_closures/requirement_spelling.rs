// A generated requires entry with a typed call has a checked lowering at
// selection. Opening it on the same proof must not lower it again.
use super::super::*;

#[test]
fn an_implicit_goal_reuses_its_selected_lowering_at_every_call_depth() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::test_terms as t;
    let file = crate::surface::parser::parse_file_items(
        "function flag(x: int32) -> int32 { if x > 0 { 1 } else { 0 } }",
    )
    .unwrap();
    let functions = ClickFunctionEnvironment::new(file.click_function_definitions());
    let predicates = PredicateEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let facts = PureFactList::from_source(&[]);
    let state =
        ExecutionState::new().with_local("n", t::int32_value(t::int32_var(Variable(913515))));
    let retained = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let proof = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("implicit pure requirement"),
        0,
        &facts,
        ParameterBinding::new(&[], &[]),
        FixedStateFrame::new(&state, &state, None, &retained),
        &names,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    for depth in [1, 4, 16] {
        let mut operand = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into()));
        for _ in 0..depth {
            operand = SyntaxTerm::Call {
                name: "flag".into(),
                arguments: vec![operand].into(),
            };
        }
        let surface = SyntaxProposition::Comparison {
            left: operand,
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::IntegerLiteral("1".into()),
        };
        let requirement = UnresolvedRequirement {
            proposition: proof
                .lower_surface_goal(&surface, "test requirement")
                .unwrap(),
            context: None,
            introductions: Default::default(),
            call_site: None,
            assertion_condition: None,
            theorem_source: None,
            statement_safety: false,
            surface: Some(crate::surface::RequirementSurface::ToLower(surface.clone())),
        };
        let (spelling, selection_work) = measure_deterministic_work(|| {
            proof
                .requirement_surface(&requirement, &ProofStep::Step)
                .unwrap()
                .unwrap()
        });
        assert!(selection_work > 0);
        let ((written, have), open_work) = measure_deterministic_work(|| {
            spelling.open_if_lowered(&requirement, HaveForm::Observed)
        });
        let have = have.expect("lowered at selection").unwrap();
        assert_eq!(written, surface);
        assert_eq!(have.body().goal(), Some(&requirement.proposition));
        assert!(
            open_work < selection_work,
            "depth {depth}: {open_work} vs {selection_work}"
        );
    }
}

/// Each condition occurs twice with operands in opposite order. Dedup and
/// written lookup must both honor the first slot without all-pairs matching.
#[test]
fn distinct_word_requirements_and_reverse_lookups_scale_with_entries() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::test_terms as t;
    let functions = ClickFunctionEnvironment::new(&[]);
    let predicates = PredicateEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let facts = PureFactList::from_source(&[]);
    let state = ExecutionState::new();
    let retained = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let proof = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("written requirements"),
        0,
        &facts,
        ParameterBinding::new(&[], &[]),
        FixedStateFrame::new(&state, &state, None, &retained),
        &names,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );

    let condition = |i, reversed| {
        let mut terms = [t::int32_variable(914100), t::int32_literal(i)];
        if reversed {
            terms.reverse();
        }
        Proposition::condition_is(
            crate::surface::tests::raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &terms[0],
                &terms[1],
            ),
            true,
        )
    };
    let requirement = |proposition| UnresolvedRequirement {
        proposition,
        context: None,
        introductions: Default::default(),
        call_site: None,
        assertion_condition: None,
        theorem_source: None,
        statement_safety: false,
        surface: None,
    };
    for compound in [false, true] {
        let entry = |i, reversed| {
            let leaf = condition(i, reversed);
            if compound {
                Proposition::Implies(Box::new(condition(255, false)), Box::new(leaf))
            } else {
                leaf
            }
        };
        let mut samples = Vec::new();
        for count in [8, 16, 32, 64] {
            let recorded = (0..count)
                .chain((0..count).rev())
                .enumerate()
                .map(|(slot, i)| requirement(entry(i, slot >= count as usize)))
                .collect::<Vec<_>>();
            let written = (0..count).rev().map(|i| entry(i, true)).collect::<Vec<_>>();
            let (_, work) = measure_deterministic_work(|| {
                let index = OpenRequirements::new(&recorded);
                let open = index.as_slice();
                assert_eq!(open.len(), count as usize);
                for (slot, lowered) in (0..open.len()).rev().zip(&written) {
                    assert_eq!(index.written_slot(&proof, lowered), Some(slot));
                }
            });
            samples.push(work);
        }
        assert!(
            samples[0] > 0 && samples.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
            "{samples:?}"
        );
    }
    // A guarded spelling can match the same written goal
    // as an indexed condition. Keep whichever was recorded first.
    let mut guarded = requirement(Proposition::Implies(
        Box::new(condition(1, false)),
        Box::new(condition(2, false)),
    ));
    guarded
        .introductions
        .push(crate::kernel::LoweringIntroduction::ObligationGuard);
    let plain = requirement(condition(2, false));
    let other = requirement(condition(3, false));
    for recorded in [[&other, &guarded, &plain], [&other, &plain, &guarded]] {
        let index = OpenRequirements::new(recorded);
        assert_eq!(index.as_slice().len(), 3);
        assert_eq!(index.written_slot(&proof, &condition(2, true)), Some(1));
    }
}
