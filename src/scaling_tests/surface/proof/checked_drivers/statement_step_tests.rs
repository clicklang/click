/// C source with one checked allocation and `returns` early returns after it.
fn fan_out(returns: usize) -> String {
    let mut c = String::from(
        "void *malloc(unsigned long size);\nvoid free(void *ptr);\n\nint g(int a) {\n    int *p = malloc(sizeof(int));\n    if (p == 0) {\n        return -1;\n    }\n    *p = a;\n    free(p);\n",
    );
    for index in 0..returns {
        c.push_str(&format!(
            "    if (a == {index}) {{\n        return {index};\n    }}\n"
        ));
    }
    c.push_str("    return -1;\n}\n");
    c
}

/// Each early return leaves the next branch to the surviving arm.
fn flat_proof(returns: usize) -> String {
    let mut proof = String::from(
        "verifying \"fan_out.c\";\n\nint g(int a) {\n    ensures result == a or result == -1;\n} by {\n    step();\n    step();\n",
    );
    let case = "    branch { true => { step(); have result == a or result == -1 by { close(); } close(); } false => {} }\n";
    proof.push_str(case);
    proof.push_str("    step();\n    step();\n");
    for _ in 0..returns {
        proof.push_str(case);
    }
    proof.push_str("    step(); have result == a or result == -1 by { close(); } close();\n}\n");
    proof
}

/// A checked statement lists only the proof cases opened since its path's
/// last statement; earlier cases are already in the path's facts and
/// presentation. Re-listing the whole case chain at every step stored
/// (entries, largest batch, multi-fact batches) of (46, 4, 13), (154, 8,
/// 29), (562, 16, 61) and (2146, 32, 125) for 4 through 32 returns.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: four early-return chain verifications"]
fn statements_list_only_cases_opened_since_the_previous_statement() {
    std::thread::Builder::new()
        .name("statement-case-listing".into())
        .stack_size(64 << 20)
        .spawn(|| {
            let mut samples = Vec::new();
            for returns in [4, 8, 16, 32] {
                let proof = flat_proof(returns);
                let c = fan_out(returns);
                crate::kernel::proof::take_statement_priority_entries();
                crate::surface::verify_c_sources(&proof, &[("fan_out.c", c.as_str())])
                    .unwrap_or_else(|error| panic!("{returns} returns: {}", error.message()));
                samples.push((
                    returns,
                    crate::kernel::proof::take_statement_priority_entries(),
                ));
            }
            for (returns, (entries, largest, batches)) in &samples {
                assert!(
                    *largest <= 2 && *batches == 0 && *entries <= 4 * returns + 8,
                    "statements must not re-list their path's case chain: {samples:?}"
                );
            }
        })
        .expect("spawn the statement-case-listing thread")
        .join()
        .expect("statement-case-listing thread");
}
