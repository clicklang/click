// A generated requires entry with a typed call has a checked lowering at
// selection. Reading it for the debug assertion must never lower it again.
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
            surface: Some(surface.clone()),
        };
        let (spelling, selection_work) = measure_deterministic_work(|| {
            proof
                .requirement_surface(&requirement, &ProofStep::Step)
                .unwrap()
                .unwrap()
        });
        assert!(selection_work > 0);
        assert_eq!(spelling.lowered.as_deref(), Some(&requirement.proposition));
        let (goal, debug_work) =
            measure_deterministic_work(|| spelling.into_implicit_goal(&proof, &requirement));
        assert_eq!(goal, surface);
        assert_eq!(debug_work, 0);
    }
}
