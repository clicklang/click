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

/// The conditional disequality strategy must leave other calls to exact closure.
/// The implicit premise was already lowered when it was selected.
#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 12.9s with parallel local builds"]
fn one_frontier_lowering_per_implicit_requirement() {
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
            count,
            "{count} entries, {spare} unrelated premises"
        );
    }
}
