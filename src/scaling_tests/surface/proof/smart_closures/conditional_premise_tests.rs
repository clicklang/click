// Scaling coverage for the closer's last strategy, which states a premise
// that reads a decided `if` with the selected arm.

/// The work of verifying `ensures y == 5` from `premises`, less that of
/// stating the same premises with a claim that is one of them.
fn conditional_premise_work(parameters: &str, premises: &str, expect_proof: bool) -> usize {
    let measure = |claim: &str| {
        let source = format!(
            "theorem c(y: int32, x: int64, z: int32{parameters}) {{ \
             requires z == 0; {premises} ensures {claim}; }}"
        );
        crate::instrumentation::measure_deterministic_work(|| {
            crate::surface::verify_c_sources(&source, &[])
        })
    };
    // Warm the session before measuring.
    measure("z == 0").0.expect("the claim is a premise");
    let (stated, baseline) = measure("z == 0");
    stated.expect("the claim is a premise");
    let (result, work) = measure("y == 5");
    match result {
        Ok(_) => assert!(expect_proof, "the claim does not follow"),
        Err(error) => {
            let error = error.to_string();
            assert!(!expect_proof, "{error}");
            assert!(!error.contains("budget"), "{error}");
        }
    }
    work.saturating_sub(baseline)
}

#[test]
fn a_conditional_premise_is_stated_beside_unrelated_conditionals() {
    let samples = [4, 16, 64].map(|unrelated| {
        let parameters = (0..unrelated)
            .map(|i| format!(", a{i}: int32, b{i}: int64"))
            .collect::<String>();
        let premises = (0..unrelated)
            .map(|i| format!("requires to_integer(if 1 == 1 {{ a{i} }} else {{ b{i} }}) == 5; "))
            .collect::<String>();
        conditional_premise_work(
            &parameters,
            &format!("{premises} requires to_integer(if 1 == 1 {{ y }} else {{ x }}) == 5;"),
            true,
        )
    });
    assert!(
        samples[2] <= samples[0] + samples[0] / 4,
        "unrelated conditionals added search: {samples:?}"
    );
}

#[test]
fn a_miss_restates_a_bounded_number_of_connected_conditionals() {
    let samples = [32, 64, 128].map(|related| {
        let premises = (0..related)
            .map(|i| {
                format!(
                    "requires to_integer(if 1 == 1 {{ y }} else {{ x }}) != {}; ",
                    i + 6
                )
            })
            .collect::<String>();
        conditional_premise_work("", &premises, false)
    });
    // At most linear in the connected premises: doubling them at most
    // doubles the added work, with an indexing factor.
    let growth = [samples[1] - samples[0], samples[2] - samples[1]];
    assert!(
        growth[1] <= growth[0] * 5 / 2,
        "restating connected conditionals is not linear: {samples:?}"
    );
}
