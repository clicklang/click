use super::*;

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

/// The proof `click expand` writes for [`fan_out`]: one proof `if` per C
/// test, written after the previous one. Each `then` arm closes its path
/// after reaching function exit, so every C branch joins on a terminal route.
fn flat_proof(returns: usize) -> String {
    let closer = "        have result == a or result == -1 by {\n            close();\n        }\n        close();\n";
    let case = |statement: usize, variable: &str, value: usize, last: bool| {
        format!(
            "    if at(region({statement}).entry, {variable}) == at(region({statement}).entry, {value}) {{\n        step();\n        step();\n{closer}    }} else {{\n        step();\n        step();\n{}    }}\n",
            if last {
                format!("        step();\n{closer}")
            } else {
                String::new()
            }
        )
    };
    let mut proof = String::from(
        "verifying \"fan_out.c\";\n\nint g(int a) {\n    ensures result == a or result == -1;\n} by {\n    step();\n    step();\n",
    );
    proof.push_str(&case(2, "p", 0, false));
    proof.push_str("    step();\n    step();\n");
    for index in 0..returns {
        proof.push_str(&case(7 + 3 * index, "a", index, index + 1 == returns));
    }
    proof.push_str("}\n");
    proof
}

/// A C branch records its terminal route in each arm as the arm opens, so a
/// terminal join shares its arms' publication instead of writing the route
/// into every path below it. In an early-return chain written as
/// sequential proof `if`s, the continuing `else` arm carries every later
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
