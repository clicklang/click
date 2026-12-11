// Scaling tests of `src/surface/proof/smart_execution.rs`: preparing a
// theorem application's argument guards must visit the selected argument and
// indexed evidence, not ambient facts, source forms, or values.
use super::*;
use crate::surface::proof::pure_theorems::PureTheoremContext;

#[test]
fn prepared_pure_application_ignores_unrelated_facts() {
    let parsed = crate::surface::parse(
        "spec enum Count { At(int32) } theorem accept(model: Count) { ensures model == model by close(); }",
    ).unwrap();
    let application = TheoremApplication {
        name: "accept".into(),
        arguments: vec![SyntaxTerm::AlgebraicConstructor {
            algebraic_type: AlgebraicTypeApplication {
                rigid: false,
                name: "Count".into(),
                arguments: vec![],
            },
            variant: "At".into(),
            arguments: vec![SyntaxTerm::Subtract(
                Box::new(SyntaxTerm::Binding("x".into())),
                Box::new(SyntaxTerm::IntegerLiteral("1".into())),
            )],
        }],
    };
    let guard = SyntaxProposition::Defined {
        expression: match &application.arguments[0] {
            SyntaxTerm::AlgebraicConstructor { arguments, .. } => arguments[0].clone(),
            _ => unreachable!(),
        },
    };
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::with_algebraic_types(
        parsed.click_function_definitions(),
        parsed.algebraic_type_definitions(),
    );
    let definitions = SpecDefinitions::new(&predicates, &functions);
    let theorems = TheoremEnvironment::new(parsed.theorem_definitions());
    let mut baseline = None;
    for size in [4usize, 16, 64, 256] {
        let mut values = ProgramValueBindings::from([(
            "x".into(),
            crate::kernel::int32(crate::kernel::OldMachineTerm::var(crate::kernel::Variable(
                90_000,
            ))),
        )]);
        let point = crate::kernel::ProgramPoint::starting_at(&crate::kernel::SymbolicMemory::new());
        let arrays = ClickArrayRefs::new();
        let lowered = lower_pure_theorem_proposition(
            "argument guard scaling",
            &guard,
            ContractEnvironment::new(&values, &arrays),
            &point,
            definitions,
        )
        .unwrap();
        let mut requires = vec![lowered.clone()];
        let mut forms = SurfacePropositionMap::default();
        forms.record_lowering(&guard, &lowered).unwrap();
        for index in 0..size {
            let name = format!("unused_{index}");
            let value = crate::kernel::int32(crate::kernel::OldMachineTerm::var(
                crate::kernel::Variable(100_000 + index as u64),
            ));
            values.insert(name.clone(), value);
            let surface = SyntaxProposition::Comparison {
                left: SyntaxTerm::Binding(name),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::IntegerLiteral(index.to_string()),
            };
            let fact = lower_pure_theorem_proposition(
                "unrelated guard fact",
                &surface,
                ContractEnvironment::new(&values, &arrays),
                &point,
                definitions,
            )
            .unwrap();
            forms.record_lowering(&surface, &fact).unwrap();
            requires.push(fact);
        }
        let context = PureTheoremContext {
            diagnostic_names: Default::default(),
            declaration_bindings: BTreeMap::new(),
            let_definitions: Vec::new(),
            point: point.clone(),
            values,
            integer_values: Default::default(),
            array_refs: arrays,
            requires: requires.clone(),
            surface_requirements: forms,
            native_parameter_types: Default::default(),
        };
        let root = Proof::for_pure_goal(
            crate::surface::ClaimId::test("argument guard scaling"),
            &requires,
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true),
            &context,
            definitions,
            &theorems,
        );
        let ((result, persistent), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                crate::persistent::measure_persistent_work(|| {
                    root.prepare_theorem_application(&application)
                        .map(|prepared| {
                            assert!(!prepared.obligations.is_empty());
                            vec![guard.clone()]
                        })
                })
            });
        assert_eq!(result.unwrap(), vec![guard.clone()]);
        let (base_work, base_persistent) = *baseline.get_or_insert((work, persistent));
        // The cold smallest fixture may initialize selected-term caches;
        // growing unrelated context must never cost more than that fixture.
        assert!(
            work <= base_work,
            "{size} unrelated facts grew argument work from {base_work} to {work}"
        );
        let index_levels = (size + 1).ilog2() as usize + 1;
        let base_levels = (4usize + 1).ilog2() as usize + 1;
        assert!(
            persistent * base_levels <= base_persistent * index_levels,
            "{size} unrelated facts exceeded logarithmic index work: {base_persistent} -> {persistent}"
        );
        assert!(root.certificate().steps().is_empty());
    }
}
