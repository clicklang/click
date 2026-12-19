/// C source with one checked allocation and `returns` early returns after it.
fn fan_out(returns: usize, last: i32) -> String {
    let mut c = String::from(
        "void *malloc(unsigned long size);\nvoid free(void *ptr);\n\nint g(int a) {\n    int *p = malloc(sizeof(int));\n    if (p == 0) {\n        return -1;\n    }\n    *p = a;\n    free(p);\n",
    );
    for index in 0..returns {
        c.push_str(&format!(
            "    if (a == {index}) {{\n        return {index};\n    }}\n"
        ));
    }
    c.push_str(&format!("    return {last};\n}}\n"));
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

/// A C branch records its terminal route in each arm as the arm opens, so a
/// terminal join shares its arms' publication instead of writing the route
/// into every path below it. In an early-return chain written as
/// sequential branches, the continuing false arm carries every later
/// path; recording the route per path at each join visited 20, 54, 170, 594
/// and 2210 paths for 4 through 64 returns, and shared none.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: four early-return chain verifications"]
fn terminal_route_joins_share_publication_along_an_early_return_chain() {
    std::thread::Builder::new()
        .name("terminal-route-sharing".into())
        .stack_size(64 << 20)
        .spawn(|| {
            let mut visits = Vec::new();
            for returns in [4, 8, 16, 32] {
                let proof = flat_proof(returns);
                let c = fan_out(returns, -1);
                crate::surface::proof::take_terminal_publication_visits();
                crate::surface::verify_c_sources(&proof, &[("fan_out.c", c.as_str())])
                    .unwrap_or_else(|error| panic!("{returns} returns: {}", error.message()));
                visits.push((
                    returns,
                    crate::surface::proof::take_terminal_publication_visits(),
                ));
                // The shared route still selects each path's own arm: a
                // false last return is refused.
                let false_c = fan_out(returns, -2);
                crate::surface::verify_c_sources(&proof, &[("fan_out.c", false_c.as_str())])
                    .expect_err("the last path's postcondition is false");
            }
            for (returns, (shared, visited)) in &visits {
                assert!(
                    *shared >= *returns && *visited <= returns + 8,
                    "terminal joins must share their arms' publication: {visits:?}"
                );
            }
        })
        .expect("spawn the terminal-route thread")
        .join()
        .expect("terminal-route thread");
}
