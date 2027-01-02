use super::*;

/// The common stream contains checked facts, including a variable private
/// to an exit. Visibility must omit that variable without interpreting a
/// single generated claim, however many other facts the exits share.
#[test]
fn common_loop_facts_keep_their_bindings_without_lowering() {
    use crate::kernel::test_terms as t;
    use crate::kernel::{CompareRelation, MachineIntegerType, Variable};
    use crate::surface::proof::surface_lowering::count_lowerings;
    use crate::surface::tests::raw_root_comparison;

    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let live = Variable(917_301);
    let private = Variable(917_302);
    let state = ExecutionState::new().with_local("n", t::int32_value(t::int32_var(live)));
    let records = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let available = PureFactList::from_source(&[]);
    let proof = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("loop exit"),
        0,
        &available,
        ParameterBinding::new(&[], &[]),
        FixedStateFrame::new(&state, &state, None, &records),
        &names,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    let bound = |v, i| {
        ExecutionPureFact::new(Proposition::condition_is(
            raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &t::int32_var(v),
                &t::int32_literal(i),
            ),
            true,
        ))
    };
    for n in [1, 8, 64] {
        let facts = (0..n)
            .map(|i| bound(live, i))
            .chain([bound(private, n)])
            .collect();
        let ((visible, added), reads) =
            count_lowerings(|| visible_loop_exit_facts(&facts, BTreeSet::new(), &proof, |_| true));
        assert_eq!(reads, 0);
        assert!(added.is_empty());
        assert_eq!(visible, (0..=n).map(|i| i < n).collect::<Vec<_>>());
    }
}

/// The typed clause describes reads. Only their values vary between exits.
/// Measure below the driver so reparsing the original spelling inside a
/// fixed-state operation cannot hide behind the typed interface.
#[test]
fn a_loop_export_binds_once_and_reads_each_exits_own_value() {
    use crate::kernel::test_terms as t;
    use crate::languages::interface::{ImportedFunction, ImportedParameter};
    use crate::surface::lowering::count_clause_elaborations;

    let function = ImportedFunction::external(
        InterfaceType::Int32,
        "count".into(),
        vec![ImportedParameter::new(InterfaceType::Int32, "n".into())],
    );
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let records = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let available = PureFactList::from_source(&[]);
    let clause = SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into())),
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::IntegerLiteral("0".into()),
    };
    for exits in [1, 8, 64] {
        let states = (0..=exits)
            .map(|i| ExecutionState::new().with_local("n", t::int32_variable_value(917_400 + i)))
            .collect::<Vec<_>>();
        let scopes = states
            .iter()
            .map(|state| {
                Proof::for_fixed_state_frontier(
                    crate::surface::ClaimId::test("loop export"),
                    0,
                    &available,
                    ParameterBinding::new(&[], &[]),
                    FixedStateFrame::new(&states[0], state, None, &records),
                    &names,
                    SpecDefinitions::new(&predicates, &functions),
                    &theorems,
                    &[],
                )
                .with_clause_scope(ClauseScope {
                    function: &function,
                    bindings: function.parameter_scope(),
                })
            })
            .collect::<Vec<_>>();
        let (actual, elaborations) = count_clause_elaborations(|| {
            let template = scopes[0].bind_loop_export(&clause).unwrap();
            scopes
                .iter()
                .map(|scope| template.at_loop_exit(scope).unwrap())
                .collect::<Vec<_>>()
        });
        assert_eq!(elaborations, 1);
        assert_ne!(actual[0], actual[1]);
        for (scope, got) in scopes.iter().zip(actual) {
            assert_eq!(got, scope.lower_surface_goal(&clause, "exit").unwrap());
        }
    }
}
