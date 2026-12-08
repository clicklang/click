// Scaling coverage for the closer's refusal of an equality goal whose sides
// the facts give distinct constants.

/// The work of verifying `ensures claim;` beside `requirements` and
/// `related` equalities to `a`, each a rewrite a search could try.
fn constant_sides_theorem_work(
    related: usize,
    requirements: &str,
    claim: &str,
) -> (Result<(), String>, usize) {
    let parameters = (0..related)
        .map(|index| format!(", y{index}: uint64"))
        .collect::<String>();
    let equalities = (0..related)
        .map(|index| format!("requires y{index} == a; "))
        .collect::<String>();
    let source = format!(
        "theorem constant_sides(a: uint64, b: uint64{parameters}) {{ \
         {requirements} {equalities}ensures {claim}; }}"
    );
    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::surface::verify_c_sources(&source, &[])
    });
    (result.map(|_| ()).map_err(|error| error.to_string()), work)
}

const CONSTANT_SIDES: &str = "requires a == 1u64; requires b == 0u64;";

#[test]
fn a_goal_with_distinct_constant_sides_is_refused_without_search() {
    // Warm the session before measuring.
    let _ = constant_sides_theorem_work(0, CONSTANT_SIDES, "a == b");
    let sizes = [4, 16, 64];
    let samples = sizes.map(|related| {
        let (result, work) = constant_sides_theorem_work(related, CONSTANT_SIDES, "a == b");
        let error = result.expect_err("the claim is false");
        assert!(
            !error.contains("budget"),
            "the refusal must not exhaust a budget: {error}"
        );
        // Stating the facts costs the same with a claim that holds.
        let (stated, baseline) = constant_sides_theorem_work(related, CONSTANT_SIDES, "a == a");
        stated.expect("the claim holds");
        work.saturating_sub(baseline)
    });
    // The refusal reads the two sides' classes; connected equalities that a
    // rewrite search would try add no closer work.
    assert!(
        samples[2] <= samples[0] + 64,
        "the closer searched a refuted goal: {samples:?}"
    );
}

#[test]
fn a_contradictory_context_still_proves_a_goal_with_distinct_constant_sides() {
    // Ex falso: `a` is both 1 and 0, so the false-looking claim holds.
    let (result, _) = constant_sides_theorem_work(
        0,
        "requires a == 1u64; requires a == 0u64; requires b == 0u64;",
        "a == 2u64",
    );
    result.expect("a contradictory context proves every claim");
}

#[test]
fn an_exact_premise_closes_in_implicit_tail_even_when_graph_holds_opposite_constant() {
    // `flag(w) == 1` puts the unfolded conditional in the equality class of 1;
    // `apply` then adds the verbatim `== 0` goal. The implicit tail must close
    // by the available premise rather than letting `refutes_equality_goal`
    // reject it ahead of `CloseByFact`.
    let source = r#"
function flag(w: uint64, a: uint64) -> int32 {
    if w == a { 1 } else { 0 }
}

theorem flag_zero(w: uint64, a: uint64) {
    requires w != a;
    ensures (if w == a { 1 } else { 0 }) == 0 by {
        close();
    }
}

theorem contradictory_unfold(w: uint64, a: uint64) {
    requires flag(w, a) == 1;
    requires w != a;
    ensures flag(w, a) == 0 by {
        reveal(flag(w, a));
        apply(flag_zero(w, a));
    }
}
"#;
    crate::surface::verify_c_sources(source, &[])
        .expect("implicit tail closes a goal that is an exact premise in scope");
}
