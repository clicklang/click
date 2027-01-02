#[test]
fn retained_pure_citations_use_singletons_without_scanning_related_or_unrelated_sources() {
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let point = crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new());
    let values = ProgramValueBindings::from([(
        "n".into(),
        crate::kernel::test_terms::int32_variable_value(987_123),
    )]);
    let source = SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into())),
        operator: ComparisonOperator::GreaterEqual,
        right: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
    };
    let expected = super::super::pure_theorems::lower_pure_theorem_proposition(
        "retained citation",
        &source,
        ContractEnvironment::new(&values, &BTreeMap::new()),
        &point,
        SpecDefinitions::new(&predicates, &functions),
    )
    .unwrap();
    let context = super::super::pure_theorems::PureTheoremContext {
        diagnostic_names: Default::default(),
        declaration_bindings: BTreeMap::new(),
        let_definitions: Vec::new(),
        point: point.clone(),
        values,
        integer_values: Default::default(),
        array_refs: BTreeMap::new(),
        requires: vec![expected.clone()],
        surface_requirements: Default::default(),
        native_parameter_types: Default::default(),
    };
    for related in [false, true] {
        let samples = [4, 16, 64].map(|size| {
            let root = Proof::for_pure_goal(
                crate::surface::ClaimId::test("retained citation"),
                &context.requires,
                Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
                &context,
                SpecDefinitions::new(&predicates, &functions),
                &theorems,
            );
            let mut proof = root.with_local_surface_fact(&source, &expected).unwrap();
            for index in 0..size {
                let different = SyntaxProposition::Comparison {
                    left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into())),
                    operator: ComparisonOperator::GreaterEqual,
                    right: SyntaxTerm::IntegerLiteral((index + 1).to_string()),
                };
                let fact = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessEqual.written(
                        crate::kernel::IntegerTerm::constant_i64(index + 1).into(),
                        crate::kernel::IntegerTerm::var(Variable(988_000 + index as u64)).into(),
                    ),
                    true,
                );
                proof = proof
                    .with_local_surface_fact(if related { &source } else { &different }, &fact)
                    .unwrap();
            }
            let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
                proof.lower_cited_surface_proposition(&source, "retained citation")
            });
            assert_eq!(lowered.unwrap(), expected);
            // The index never gives authority to a missing premise.
            let missing = Proof::for_pure_goal(
                crate::surface::ClaimId::test("missing citation"),
                &[],
                Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
                &context,
                SpecDefinitions::new(&predicates, &functions),
                &theorems,
            )
            .with_local_surface_fact(&source, &expected)
            .unwrap();
            let lowered = missing
                .lower_cited_surface_proposition(&source, "missing citation")
                .unwrap();
            assert!(
                !missing
                    .facts()
                    .listed_premise_available(&lowered, &[], false)
            );
            work
        });
        assert!(samples[0] > 0);
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 8),
            "source bucket scan (related={related}): {samples:?}"
        );
    }
}

/// Matching a written requirement and opening its body share one goal,
/// even if the proof orders the requirements differently from the callee.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn one_frontier_lowering_per_written_requirement() {
    let c = "int32 caller(int32 a, int32 spare) { return callee(a); }";
    let clauses = |name: &str, count: usize| {
        (1..=count)
            .map(|i| format!("    requires {name} != -{i};\n"))
            .collect::<String>()
    };
    for count in [1, 2, 4, 8] {
        for spare in [1, 16] {
            let entries = (1..=count)
                .rev()
                .map(|i| format!("        requires a != -{i} by {{ close(); }}\n"))
                .collect::<String>();
            let source = format!(
                r#"verifying "call.c";
extern int32 callee(int32 x) {{
{}    ensures result == x;
}}
int32 caller(int32 a, int32 spare) {{
{}{}    ensures result == a;
}} by {{
    step() {{
{entries}    }}
    step();
    close();
}}"#,
                clauses("x", count),
                clauses("spare", spare),
                clauses("a", count)
            );
            let inputs = [("call.c", c)];
            let label =
                crate::surface::claim_labels::claim(&source, &inputs, "ensures result == a");
            FRONTIER_LOWERINGS.set(0);
            crate::surface::without_implicit_solve_for_claim(&label, || {
                crate::surface::verify_c_sources(&source, &inputs).map_err(|error| error.report())
            })
            .unwrap();
            assert_eq!(
                FRONTIER_LOWERINGS.get(),
                count,
                "{count} entries, {spare} unrelated premises"
            );
        }
    }
}

/// These calls need two introductions per requirement. Neither choosing
/// the proof nor indexing its antecedent needs a second lowering. The one
/// authored `have` in the tactic body still goes through the ordinary checker.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 7.1s with parallel local builds at the first size"]
fn implicit_tactic_requirements_use_the_instantiated_goals() {
    let c = [("call.c", "int caller(int a) { return a; }")];
    for count in [1, 2, 4] {
        let clauses = (0..count)
            .map(|i| format!("    requires forall (k: int32) {{ k < {i} implies k < {i} }};\n"))
            .collect::<String>();
        let source = format!(
            r#"verifying "call.c";
tactic checked(x: int32) {{
{clauses}    ensures x == x;
}} by {{ have x == x by close(); }}
int32 caller(int32 a) {{
    ensures result == a;
}} by {{
    checked(a);
    step();
    close();
}}"#
        );
        FRONTIER_LOWERINGS.set(0);
        crate::surface::verify_c_sources(&source, &c)
            .map_err(|error| error.report())
            .unwrap();
        assert_eq!(FRONTIER_LOWERINGS.get(), 1, "{count} instantiated clauses");
    }
}

/// The call prepared each signed disequality, including its introductions.
/// Opening its implicit proof reads no new source, at any ambient size.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 12.9s with parallel local builds"]
fn implicit_call_requirements_use_the_instantiated_goals() {
    let c = "int32 caller(int32 a, int32 spare) { return callee(a); }";
    let clauses = |name: &str, count: usize| {
        (1..=count)
            .map(|i| format!("    requires {name} != -{i};\n"))
            .collect::<String>()
    };
    for (count, spare) in [(1, 1), (2, 4), (4, 1), (4, 16)] {
        let source = format!(
            r#"verifying "call.c";
extern int32 callee(int32 x) {{
{}    ensures result == x;
}}
int32 caller(int32 a, int32 spare) {{
{}{}    ensures result == a;
}} by {{
    step();
    step();
    close();
}}"#,
            clauses("x", count),
            clauses("spare", spare),
            clauses("a", count)
        );
        FRONTIER_LOWERINGS.set(0);
        crate::surface::verify_c_sources(&source, &[("call.c", c)])
            .map_err(|error| error.report())
            .unwrap();
        assert_eq!(
            FRONTIER_LOWERINGS.get(),
            0,
            "{count} entries, {spare} unrelated premises"
        );
    }
}

/// A fold prepares every body goal once. Both the named and composite
/// forms need introductions, even when the source is kept for expansion.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: verifies bare and explicit folds at several sizes"]
fn folds_open_the_instantiated_body_clauses() {
    let c = [("make.c", "void make(int x, int spare) {}")];
    let mut work = Vec::new();
    for (count, spare) in [(1, 0), (2, 0), (4, 0), (4, 8), (0, 0)] {
        // A single `by` names no new proposition either.
        let proof = if count == 0 { " by { close(); }" } else { ";" };
        let facts = (0..count)
            .map(|i| format!("    fact forall (k: int32) {{ k < {i} implies k < {i} }};\n"))
            .collect::<String>();
        let unrelated = (1..=spare)
            .map(|i| format!("    requires spare != -{i};\n"))
            .collect::<String>();
        let source = format!(
            r#"verifying "make.c";
resource marker(n: int32) {{
    fact n > 0;
{facts}}}
resource token(n: int32) {{
    field value: int32;
    fact value > 0;
{facts}}}
void make(int32 x, int32 spare) {{
    requires x > 0;
{unrelated}    produces marker(x);
    produces p: token(x);
}} by {{
    fold(marker(x)){proof}
    let p = fold(token(x), {{ value: x }}){proof}
    step_until(function.exit);
    close();
}}"#
        );
        FRONTIER_LOWERINGS.set(0);
        let (verified, samples) = crate::instrumentation::collect_tactic_work(|| {
            crate::surface::verify_c_sources(&source, &c)
        });
        verified.unwrap_or_else(|error| panic!("{}", error.report()));
        assert_eq!(
            FRONTIER_LOWERINGS.get(),
            0,
            "{count} quantified facts, {spare} unrelated"
        );
        if count == 0 {
            // An explicit `requires` entry does state a new proposition.
            // Each fold should lower just its own written entry.
            let written = source.replace(proof, " { requires x > 0 by close(); }");
            FRONTIER_LOWERINGS.set(0);
            crate::surface::verify_c_sources(&written, &c)
                .unwrap_or_else(|error| panic!("{}", error.report()));
            assert_eq!(FRONTIER_LOWERINGS.get(), 2);
            continue;
        }
        let folds = samples
            .iter()
            .filter(|sample| sample.tactic.tactic_name == "fold")
            .map(|sample| sample.inclusive_work)
            .collect::<Vec<_>>();
        assert_eq!(folds.len(), 2);
        work.push(folds);
    }
    for form in 0..2 {
        assert!(
            work[0][form] > 0 && work[..3].windows(2).all(|w| w[1][form] <= 3 * w[0][form]),
            "{work:?}"
        );
        assert!(work[3][form] <= work[2][form] + 32, "{work:?}");
    }
}

/// The written `have` states one goal. The application's quantified premises
/// each need two introductions but no new statement at the execution frontier.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: verifies theorem applications at several sizes"]
fn apply_opens_prepared_premises_inside_have() {
    let c = [("use.c", "void use_it(int a, int spare) {}")];
    let mut work = Vec::new();
    for (count, spare) in [(1, 0), (2, 0), (4, 0), (4, 8)] {
        let clauses = (0..count)
            .map(|i| format!("    requires forall (k: int32) {{ k < {i} implies k < {i} }};\n"))
            .collect::<String>();
        let unrelated = (1..=spare)
            .map(|i| format!("    requires spare != -{i};\n"))
            .collect::<String>();
        let source = format!(
            r#"verifying "use.c";
theorem nonnegative(n: int32) {{
{clauses}    requires n >= 0;
    ensures n >= 0 by close();
}}
void use_it(int32 a, int32 spare) {{
{unrelated}    requires a >= 0;
    ensures a == a;
}} by {{
    have a >= 0 by {{ apply(nonnegative(a)); close(); }}
    step_until(function.exit);
    close();
}}"#
        );
        FRONTIER_LOWERINGS.set(0);
        let (verified, samples) = crate::instrumentation::collect_tactic_work(|| {
            crate::surface::verify_c_sources(&source, &c)
        });
        verified.unwrap_or_else(|error| panic!("{}", error.report()));
        assert_eq!(
            FRONTIER_LOWERINGS.get(),
            1,
            "{count} clauses, {spare} unrelated"
        );
        assert_eq!(
            samples
                .iter()
                .filter(|sample| sample.tactic.tactic_name == "implicit closer")
                .count(),
            count,
            "each missing premise needs its own proof"
        );
        work.push(
            samples
                .iter()
                .find(|sample| sample.tactic.tactic_name == "have")
                .expect("the written have owns its nested application")
                .inclusive_work,
        );
    }
    assert!(
        work[0] > 0 && work[..3].windows(2).all(|w| w[1] <= 3 * w[0]),
        "{work:?}"
    );
    assert!(work[3] <= work[2] + 32, "{work:?}");
}

#[test]
fn finite_rows_bind_once_and_read_each_concrete_value() {
    use crate::kernel::test_terms as t;
    use crate::languages::interface::{ImportedFunction, ImportedParameter};
    use crate::surface::lowering::count_clause_elaborations;

    let function = ImportedFunction::external(
        InterfaceType::Int32,
        "check".into(),
        vec![ImportedParameter::new(InterfaceType::Int32, "n".into())],
    );
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let records = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let available = PureFactList::from_source(&[]);
    let state = ExecutionState::new().with_local("n", t::int32_variable_value(917_381));
    let proof = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("enumeration"),
        0,
        &available,
        ParameterBinding::new(&[], &[]),
        FixedStateFrame::new(&state, &state, None, &records),
        &names,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    )
    .with_clause_scope(ClauseScope {
        function: &function,
        bindings: function.parameter_scope(),
    });
    let name = SurfaceBinder::fresh();
    let comparison = |right| SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into())),
        operator: ComparisonOperator::Equal,
        right,
    };
    let mut table = FiniteTable::new(vec![name.clone()], comparison(name.reference()));
    let cases = (0..8)
        .map(|i| {
            let value = crate::kernel::StoredProgramValue::from(int32(i));
            let spelling = comparison(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                value.clone(),
            )));
            let expected = proof.lower_surface_goal(&spelling, "case").unwrap();
            (value, expected)
        })
        .collect::<Vec<_>>();
    assert_ne!(cases[0].1, cases[1].1);
    let (_, elaborations) = count_clause_elaborations(|| {
        for (value, expected) in &cases {
            let scope = proof
                .driver()
                .open_enumeration_case(&mut table, expected.clone(), std::slice::from_ref(value))
                .unwrap()
                .unwrap();
            assert_eq!(scope.body().goal(), Some(expected));
        }
    });
    assert_eq!(elaborations, 1);
}
