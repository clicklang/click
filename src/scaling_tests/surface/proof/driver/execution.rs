// Scaling tests of tactic-budget attribution in src/surface/proof/driver/execution.rs.
use crate::instrumentation::VerificationEvent;

/// A `maintain` body whose `match` has `constructors` arms, all continuing.
fn maintenance_match_source(constructors: usize) -> String {
    let names = (0..constructors)
        .map(|index| format!("C{index}"))
        .collect::<Vec<_>>()
        .join(", ");
    let arms = (0..constructors)
        .map(|index| format!("                Choice::C{index} => {{}},\n"))
        .collect::<String>();
    format!(
        "verifying \"count.c\";\n\
         spec enum Choice {{ {names} }}\n\
         resource choice(p: int32*) {{\n    field model: Choice;\n    owns p[0..1];\n}}\n\
         int32 count_down(int32 n, int32* p) {{\n    requires n >= 0;\n    owns c: choice(p);\n    ensures result == 0;\n}} by {{\n\
         \x20   loop {{\n        owns c: choice(p);\n        invariant n >= 0;\n        decreases n;\n        maintain by {{\n\
         \x20           match c.model ensuring {{ fact n > 0; }} {{\n{arms}            }}\n\
         \x20           have n > 0 by close();\n            step();\n        }}\n    }}\n    step();\n    close();\n}}\n"
    )
}

/// A written `match` in a loop body is a control tactic of its own: its case
/// partition charges its budget, not the enclosing `loop`'s. Before the match
/// was scoped, the loop's charge grew with the match's arm count (7,253,
/// 10,442 and 16,783 units at 3, 12 and 30 arms) while no `match` was timed.
#[test]
fn a_loop_body_match_charges_its_own_budget_not_the_loops() {
    const C: &str = "int count_down(int n, int *p) {\n    while (n > 0) {\n        n--;\n    }\n    return n;\n}\n";
    let mut loop_work = Vec::new();
    let mut match_work = Vec::new();
    for constructors in [3, 12, 30] {
        let click = maintenance_match_source(constructors);
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(&click, &[("count.c", C)])
        });
        result.unwrap_or_else(|error| panic!("{constructors} arms: {}", error.report()));
        let finished = |name: &str| {
            events
                .iter()
                .filter_map(|event| match event {
                    VerificationEvent::TacticFinished { tactic, work, .. }
                        if tactic.tactic_name == name =>
                    {
                        Some((tactic.class.clone(), *work))
                    }
                    _ => None,
                })
                .max_by_key(|(_, work)| *work)
                .unwrap_or_else(|| panic!("{constructors} arms: no `{name}` tactic finished"))
        };
        let (match_class, matched) = finished("match");
        assert_eq!(
            match_class, "control",
            "a written `match` is a control tactic"
        );
        loop_work.push(finished("loop").1);
        match_work.push(matched);
    }
    assert!(
        loop_work.iter().all(|work| *work == loop_work[0]),
        "the loop's own charge grew with its body's match arms: {loop_work:?}"
    );
    assert!(
        match_work[0] < match_work[1] && match_work[1] < match_work[2],
        "the match's partition work is charged to the match: {match_work:?}"
    );
}

/// A terminal `if` in `maintain` whose arms reach separate loop boundaries
/// (back-edge vs `break`) must run each arm once rather than speculatively
/// running both arms for a join, declining at the boundary, and re-running
/// them in the terminal preservation driver.
#[test]
fn a_terminal_maintenance_if_runs_each_arm_once() {
    const C: &str = "int count_down(int n) {\n    while (1) {\n        if (n > 0) {\n            n--;\n        } else {\n            break;\n        }\n    }\n    return n;\n}\n";
    let click = "\
verifying \"count.c\";
int32 count_down(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            if n > 0 {
                let then_entry = loop(0).head;
                branch {
                    true => {
                        step();
                    }
                    false => {
                        close();
                    }
                }
            } else {
                let else_entry = loop(0).head;
                branch {
                    true => {
                        close();
                    }
                    false => {
                        step();
                    }
                }
            }
        }
    }
    step();
    close();
}
";
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(click, &[("count.c", C)])
    });
    result.unwrap_or_else(|error| panic!("terminal maintenance if failed: {}", error.report()));
    let alias_count = events
        .iter()
        .filter(|event| {
            matches!(
                event,
                VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "let"
            )
        })
        .count();
    assert_eq!(
        alias_count, 2,
        "expected each terminal `if` arm to execute its point binding exactly once, got {alias_count}"
    );
}

/// A private proof can coexist with a live continuation in every arm.
/// Count executed source bindings, including the sole shared suffix.
fn check_partial_join_bindings(size: usize, deep: bool) {
    const C: &str = "int count_down(int n, int *p) { while (n > 0) { n--; } return n; }";

    let mut source = maintenance_match_source(if deep { 1 } else { size });
    let mut nested = String::new();
    for index in 0..size {
        let arm = format!(
            "if n == {} {{ let private_{index} = loop(0).head; finish(); step(); }} else {{ {nested} }}",
            index + 1
        );
        if deep {
            nested = arm;
        } else {
            source = source.replace(
                &format!("Choice::C{index} => {{}}"),
                &format!("Choice::C{index} => {{ {arm} }}"),
            );
        }
    }
    if deep {
        source = source.replace("Choice::C0 => {}", &format!("Choice::C0 => {{ {nested} }}"));
    }
    source = source.replace("have n > 0 by close();", "let shared = loop(0).head;");
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(&source, &[("count.c", C)])
    });
    result.unwrap_or_else(|error| panic!("size {size}, deep {deep}: {}", error.report()));
    let bindings = events
        .iter()
        .filter(|event| {
            matches!(
                event,
                VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "let"
            )
        })
        .count();
    assert_eq!(bindings, size + 1, "size {size}, deep {deep}");
}

#[test]
fn nested_partial_joins_run_each_binding_once() {
    for size in [3, 6] {
        check_partial_join_bindings(size, true);
    }
}

#[test]
fn wide_partial_joins_run_each_binding_once() {
    for size in [3, 6] {
        check_partial_join_bindings(size, false);
    }
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: larger partial join binding counts"]
fn large_partial_joins_run_each_binding_once() {
    for deep in [false, true] {
        check_partial_join_bindings(12, deep);
    }
}

/// A live arm cannot close before return without a contradiction. The
/// failed close must not restart the arm and check its have a second time.
#[test]
fn an_unsuccessful_refutation_checks_its_prefix_once() {
    let source = r#"verifying "id.c";
int32 id(int32 x) {
    ensures result == x;
} by {
    if x == 0 { have x == 0; close(); } else {}
    step();
}
"#;
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(source, &[("id.c", "int id(int x) { return x; }")])
    });
    let error = result.expect_err("the live arm cannot close").report();
    assert!(
        error.contains("closes the outcome claims at function exit"),
        "{error}"
    );
    let count = events
        .iter()
        .filter(|event| {
            matches!(
                event,
                VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have"
            )
        })
        .count();
    assert_eq!(count, 1);
}

/// A resource operation or a new local must not send the continuation
/// back through one contract proof per private exit.
#[test]
fn return_block_checks_each_operation_once() {
    let fixture = include_str!("../../../../../mdtests/partial_join_return_block.md");
    let block = |start: &str| {
        fixture
            .split_once(start)
            .unwrap()
            .1
            .split_once("```")
            .unwrap()
            .0
    };
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(
            block("```click\n"),
            &[("block.c", block("```c filename=block.c\n"))],
        )
    });
    result.unwrap_or_else(|error| panic!("{}", error.report()));
    let mut sites = std::collections::BTreeSet::new();
    for event in events {
        if let VerificationEvent::TacticFinished { tactic, .. } = event
            && matches!(
                tactic.tactic_name.as_str(),
                "obtain" | "unfold" | "fold" | "observe" | "have"
            )
        {
            assert!(
                sites.insert((tactic.tactic_name, tactic.source_index)),
                "replayed source {}",
                tactic.source_index
            );
        }
    }
    for (name, count) in [
        ("obtain", 1),
        ("unfold", 2),
        ("fold", 4),
        ("observe", 1),
        ("have", 3),
    ] {
        assert_eq!(
            sites.iter().filter(|(tactic, _)| tactic == name).count(),
            count,
            "{name}"
        );
    }
}

/// When every descendant finishes, the shared prefix still has an owner.
#[test]
fn returned_private_exits_share_their_arm_prefix() {
    let source = r#"verifying "id.c";
resource cell() { field model: int32; }
int32 id(int32 x, int32 y) {
    owns r: cell();
    ensures result == x;
} by {
    step();
    if x == 1 {
        unfold(r);
        if y == 2 { finish(); fold(r); close(); }
        else { finish(); fold(r); close(); }
    } else { finish(); close(); }
}
"#;
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(source, &[("id.c", "int id(int x, int y) { return x; }")])
    });
    result.unwrap_or_else(|error| panic!("{}", error.report()));
    let visits = |name: &str| {
        events.iter().filter(|event|matches!(event, VerificationEvent::TacticFinished{tactic,..} if tactic.tactic_name==name)).count()
    };
    assert_eq!(visits("unfold"), 1);
    assert_eq!(visits("fold"), 2);
}

/// Each level contributes a private finish and another survivor of the
/// same return. Count actual interpretations, independent of serialization.
#[test]
fn returned_partial_joins_run_the_shared_suffix_once() {
    for (size, sequential) in [
        (1, false),
        (4, false),
        (8, false),
        (2, true),
        (3, true),
        (6, true),
    ] {
        let mut nested = String::new();
        for n in 1..=size {
            let arm = format!("if y == {n} {{ finish(); close(); close(); }} else {{}}");
            nested = if sequential {
                let between = if n > 1 {
                    "have result > 0 by close();"
                } else {
                    ""
                };
                format!("if x == {n} {{ {arm} }} else {{}} {between} {nested}")
            } else {
                format!("if x == {n} {{ {arm} }} else {{ {nested} }}")
            };
        }
        let source = format!(
            r#"verifying "id.c";
            int32 id(int32 x, int32 y) {{
                requires x > 0;
                ensures result == x;
                ensures result > 0;
            }} by {{
                step();
                {nested}
                have result == x by close();
                close();
                close();
            }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(
                &source,
                &[("id.c", "int id(int x, int y) { return x; }")],
            )
        });
        result.unwrap_or_else(|error| panic!("size {size}: {}", error.report()));
        let mut visited = std::collections::BTreeSet::new();
        for event in events {
            if let VerificationEvent::TacticFinished { tactic, .. } = event
                && tactic.tactic_name == "have"
            {
                assert!(
                    visited.insert(tactic.source_index),
                    "shared have at source {} ran twice at size {size}",
                    tactic.source_index
                );
            }
        }
        assert_eq!(visited.len(), if sequential { size } else { 1 });
    }
}

/// A written cases block has one continuation regardless of the number
/// or positions of private exits, including exits nested inside an if.
#[test]
fn returned_cases_run_the_shared_suffix_once() {
    for width in [2, 3, 6] {
        let cover = (0..width)
            .map(|i| format!("x == {i}"))
            .collect::<Vec<_>>()
            .join(" or ");
        let arms = (0..width)
            .map(|i| {
                let body = match i {
                    0 => "if y == 0 { finish(); close(); } else {}",
                    _ if i % 2 == 1 && i + 1 < width => "finish(); close();",
                    _ => "",
                };
                format!("x == {i} => {{ {body} }}")
            })
            .collect::<Vec<_>>()
            .join(",\n");
        let source = format!(
            r#"verifying "id.c";
        int32 id(int32 x, int32 y) {{
            requires {cover};
            ensures result == x;
        }} by {{
            step();
            cases {{ {arms} }}
            have result == x by close();
            close();
        }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(
                &source,
                &[("id.c", "int id(int x, int y) { return x; }")],
            )
        });
        result.unwrap_or_else(|error| panic!("width {width}: {}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, 1, "width {width}");
    }
}

/// Constructor declaration order need not agree with written arm order.
/// Neither order nor the number of private exits duplicates the suffix.
#[test]
fn returned_matches_run_the_shared_suffix_once() {
    for width in [3, 6, 12] {
        let variants = (0..width)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let arms = (0..width)
            .rev()
            .map(|i| {
                let body = match i {
                    0 => "if x == 0 { finish(); close(); } else {}",
                    i if i % 2 == 1 => "finish(); close();",
                    _ => "",
                };
                format!("Choice::V{i} => {{ {body} }},")
            })
            .collect::<String>();
        let source = format!(
            r#"verifying "id.c";
        spec enum Choice {{ {variants} }}
        resource choice() {{ field model: Choice; }}
        int32 id(int32 x) {{
            owns c: choice();
            ensures result == x;
        }} by {{
            step();
            match c.model {{ {arms} }}
            have result == x by close();
            close();
        }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(&source, &[("id.c", "int id(int x) { return x; }")])
        });
        result.unwrap_or_else(|error| panic!("width {width}: {}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, 1, "width {width}");
    }
}

/// Bare if arms have no proposition goal. Expansion must leave them
/// bare and emit each successive split once on the returned outcome.
#[test]
fn bare_return_ifs_expand_and_replay_in_sequence() {
    use crate::surface::proof::claim_proofs::RETURN_PARTITIONS_REUSED;
    use crate::surface::{
        ContractProofClaim, expand_c_claim_source, verify_c_sources, without_implicit_solve,
    };
    let sources = [("p.c", "int f(int x) { return x; }")];
    let mut previous = None;
    for size in [2, 4, 8] {
        let body = (0..size)
            .map(|i| format!("if x == {i} {{ have result == x; }} else {{ have result == x; }}\n"))
            .collect::<String>();
        let source = format!(
            r#"verifying "p.c";
            int f(int x) {{
                ensures result == x;
            }} by {{
                step();
                {body}
                close();
            }}"#
        );
        let expanded =
            expand_c_claim_source(&source, &sources, "f", ContractProofClaim::Grouped).unwrap();
        assert_eq!(expanded.matches("if x").count(), size, "{expanded}");
        assert!(!expanded.contains("ensuring"), "{expanded}");
        RETURN_PARTITIONS_REUSED.set(0);
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            without_implicit_solve(|| verify_c_sources(&expanded, &sources))
        });
        checked.unwrap();
        assert_eq!(RETURN_PARTITIONS_REUSED.get(), size);
        if let Some(before) = previous {
            assert!(work <= 3 * before, "size {size}: {before} -> {work}");
        }
        previous = Some(work);
    }
}

/// Each completion contributes to the outer interface once. Its sibling
/// is the sole input of the next split and retains the negative guard.
#[test]
fn successive_inner_finishes_keep_one_certificate_per_split() {
    use crate::surface::{
        ContractProofClaim, expand_c_claim_source, verify_c_sources, without_implicit_solve,
    };
    let sources = [("p.c", "int f(int x, int y) { return x; }")];
    let mut previous = None;
    for size in [2, 4, 8] {
        let body = (0..size)
            .map(|i| format!("if y == {i} {{ finish(); close(); }} else {{}} have y != {i};\n"))
            .collect::<String>();
        let source = format!(
            r#"verifying "p.c";
            int f(int x, int y) {{
                ensures result == x;
            }} by {{
                step();
                if x == 0 ensuring {{ fact result == x; }} then {{
                    {body}
                }} else {{}}
                close();
            }}"#
        );
        let expanded =
            expand_c_claim_source(&source, &sources, "f", ContractProofClaim::Grouped).unwrap();
        assert_eq!(expanded.matches("finish();").count(), size, "{expanded}");
        assert_eq!(expanded.matches("have y !=").count(), size, "{expanded}");
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            without_implicit_solve(|| verify_c_sources(&expanded, &sources))
        });
        checked.unwrap();
        if let Some(before) = previous {
            assert!(work <= 3 * before, "size {size}: {before} -> {work}");
        }
        previous = Some(work);
    }
}

/// A private sibling makes the outer split a deferred outcome partition.
/// Inner splits must join before the next written split is interpreted.
#[test]
fn nested_return_splits_expand_once_per_occurrence() {
    use crate::surface::{
        ContractProofClaim, expand_c_claim_source, verify_c_sources, without_implicit_solve,
    };
    for size in [2, 4, 6] {
        let args = (0..=size)
            .map(|i| format!("int x{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let c = format!("int probe({args}) {{ return x0; }}");
        let sources = [("p.c", c.as_str())];
        let body = (1..=size)
            .map(|i| match (size, i) {
                (2, 1) => "if x1 == 0 { have true implies result == x0; }
                           else { have true implies result == x0; }
                           apply(true implies result == x0);\n"
                    .to_string(),
                (4, 1 | 2) => {
                    format!("if x{i} == 0 {{ finish(); close(); }} else {{}} have x{i} != 0;\n")
                }
                _ => format!("if x{i} == 0 {{}} else {{}}\n"),
            })
            .collect::<String>();
        let source = format!(
            r#"verifying "p.c";
            int probe({args}) {{
                ensures result == x0;
            }} by {{
                step();
                if x0 == 0 {{
                    {body}
                }} else {{ finish(); close(); }}
                have result == x0;
                close();
            }}"#
        );
        let expanded =
            expand_c_claim_source(&source, &sources, "probe", ContractProofClaim::Grouped).unwrap();
        assert_eq!(expanded.matches("if x").count(), size + 1, "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &sources)).unwrap();
    }
}

/// Each nested split has a private exit. Only the surviving path reaches
/// the shared fact and final return, regardless of which arm leaves.
#[test]
fn live_if_checks_the_shared_suffix_once() {
    for depth in [2, 4, 8] {
        let mut body = String::new();
        for i in 0..depth {
            let exit = "finish(); step();";
            let (left, right) = if i % 2 == 0 {
                (exit, body.as_str())
            } else {
                (body.as_str(), exit)
            };
            let op = if i % 2 == 0 { "==" } else { "!=" };
            body = format!("if n {op} {i} {{ {left} }} else {{ {right} }}");
        }
        let source = format!(
            r#"verifying "zero.c";
            int32 zero(int32 n) {{
                ensures result == 0;
            }} by {{
                if n >= 0 {{ {body} }} else {{}}
                have n == n by close();
                step();
                close();
            }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(
                &source,
                &[("zero.c", "int zero(int n) { return 0; }")],
            )
        });
        result.unwrap_or_else(|error| panic!("depth {depth}: {}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, 1, "depth {depth}");
    }
}

/// A full departure and a nested private exit can coexist in a wide split.
/// Neither changes how often we check the shared suffix.
#[test]
fn wide_live_splits_check_the_suffix_once() {
    for width in [3, 6, 12] {
        let variants = (0..width)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let cover = (0..width)
            .map(|i| format!("x == {i}"))
            .collect::<Vec<_>>()
            .join(" or ");
        let mut cases = String::new();
        let mut constructors = String::new();
        for i in 0..width {
            let body = match i {
                0 => "if y == 0 { finish(); step(); close(); } else {}",
                i if i % 2 == 1 => "finish(); step(); close();",
                _ => "",
            };
            let variant = width - i - 1;
            cases.push_str(&format!("x == {i} => {{ {body} }},"));
            constructors.push_str(&format!("Choice::V{variant} => {{ {body} }},"));
        }
        for split in [
            format!("cases {{ {cases} }}"),
            format!("match c.model {{ {constructors} }}"),
        ] {
            let source = format!(
                r#"verifying "id.c";
                spec enum Choice {{ {variants} }}
                resource choice() {{ field model: Choice; }}
                int32 id(int32 x, int32 y) {{
                    requires {cover};
                    owns c: choice();
                    ensures result == x;
                }} by {{
                    {split}
                    have x == x by close();
                    step();
                    close();
                }}"#
            );
            let (checked, events) = crate::instrumentation::collect(|| {
                crate::surface::verify_c_sources(
                    &source,
                    &[("id.c", "int id(int x, int y) { return x; }")],
                )
            });
            checked.unwrap_or_else(|error| panic!("{split}: {}", error.report()));
            let visits = events.iter().filter(|event| {
                matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
            }).count();
            assert_eq!(visits, 1, "{split}");
        }
    }
}

/// Each fork has one exit and one continuation. A longer chain must still
/// execute the final shared tactic once, even with private throw proofs.
#[test]
fn execution_forks_visit_the_shared_suffix_once() {
    // Fourteen siblings exceed the region depth limit if a handoff recurses.
    for count in [1, 3, 14] {
        for calls in [false, true] {
            let mut c = String::from("int helper(int x) { return x; } int caller(int x) {");
            let mut body = String::new();
            for i in 0..count {
                if calls {
                    c.push_str(&format!("int y{i} = helper(x);"));
                    body.push_str("step(); outcomes { returned => {} threw => { finish(); close(); } } step();");
                } else {
                    c.push_str(&format!("if (x == {i}) return x;"));
                    body.push_str("branch { true => { step(); close(); } false => {} }");
                }
            }
            c.push_str("return x; }");
            let exceptional = if calls { "throws int32" } else { "" };
            let claim = if calls {
                "exceptional ensures exception == 7;"
            } else {
                ""
            };
            let source = format!(
                r#"verifying "fork.c";
                int32 helper(int32 x) throws int32 {{
                    ensures result == x;
                    exceptional ensures exception == 7;
                }}
                int32 caller(int32 x) {exceptional} {{
                    ensures result == x;
                    {claim}
                }} by {{
                    {body}
                    have x == x by close();
                    step();
                    close();
                }}"#
            );
            let (checked, events) = crate::instrumentation::collect(|| {
                crate::surface::verify_c_sources(&source, &[("fork.c", &c)])
            });
            checked.unwrap_or_else(|error| panic!("{source}: {}", error.report()));
            let visits = events.iter().filter(|event| {
                matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
            }).count();
            assert_eq!(visits, 1, "{source}");
        }
    }
}

/// The same live split can appear directly in the function or inside a
/// surviving arm. Only the x != 0 path reaches the shared assertion.
#[test]
fn live_dispatch_preserves_the_survivor_in_both_scopes() {
    let body = r#"
        cases {
            x == 0 => { finish(); step(); close(); }
            x != 0 => {}
        }
        have x != 0 by close();
    "#;
    for script in [
        body.to_owned(),
        format!("if y == 0 {{ finish(); step(); close(); }} else {{ {body} }}"),
    ] {
        let source = format!(
            r#"verifying "id.c";
            int32 id(int32 x, int32 y) {{
                requires x == 0 or x != 0;
                ensures result == x;
            }} by {{
                {script}
                step();
                close();
            }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(
                &source,
                &[("id.c", "int id(int x, int y) { return x; }")],
            )
        });
        result.unwrap_or_else(|error| panic!("{script}: {}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, 1, "{script}");
    }
}

/// Returning inside the scope on the surviving path must not restart the
/// scope to reconstruct the two exits.
#[test]
fn scoped_private_exit_checks_each_assertion_once() {
    let source = r#"verifying "id.c";
        resource slot(p: int32*) {
            field model: int32;
            owns p[0..1];
        }
        int32 id(int32* p, int32 x) {
            owns r: slot(p);
            ensures result == x;
        } by {
            with(r) {
                if x == 0 { finish(); have x == 0 by close(); step(); } else {}
                have x != 0 by close();
                step();
            }
        }"#;
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(source, &[("id.c", "int id(int *p, int x) { return x; }")])
    });
    result.unwrap_or_else(|error| panic!("{}", error.report()));
    let visits = events.iter().filter(|event| {
        matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
    }).count();
    assert_eq!(visits, 2);
}

/// A checked return has the same continuation ownership as explicit finish.
/// The live paths join before the assertion outside the resource scope.
#[test]
fn resource_scope_checks_the_outer_suffix_once() {
    let binary = "x != 0 or x == 0";
    for (coverage, split, assertion) in [
        (
            "x == 1 or x != 1",
            "if x == 0 { step(); } else {} cases { x == 1 => { step(); } x != 1 => {} }",
            "x != 0 and x != 1",
        ),
        (binary, "if x == 0 { step(); } else {}", "x != 0"),
        (binary, "if x == 0 { finish(); step(); } else {}", "x != 0"),
        (
            binary,
            "cases { x != 0 => {} x == 0 => { step(); } }",
            "x != 0",
        ),
        (
            "x == 1 or x == 0 or x == 2",
            "cases { x == 1 => {} x == 0 => { step(); } x == 2 => {} }",
            "x == x",
        ),
    ] {
        let source = format!(
            r#"verifying "id.c";
            resource slot(p: int32*) {{
                field model: int32;
                owns p[0..1];
            }}
            int32 id(int32* p, int32 x) {{
                requires {coverage};
                owns r: slot(p);
                ensures result == x;
            }} by {{
                with(r) {{ {split} }}
                have {assertion} by close();
                step();
            }}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(
                &source,
                &[("id.c", "int id(int *p, int x) { return x; }")],
            )
        });
        result.unwrap_or_else(|error| panic!("{split}: {}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, 1, "{split}");
    }
}

#[test]
fn each_enclosing_scope_runs_its_continuation_once() {
    let source = r#"verifying "id.c";
        resource slot(p: int32*) { field model: int32; owns p[0..1]; }
        int32 id(int32* p, int32* q, int32* r, int32 x) {
            owns a: slot(p);
            owns b: slot(q);
            owns c: slot(r);
            ensures result == x;
        } by {
            with(a) {
                with(b) {
                    with(c) {
                        if x == 0 { step(); } else {}
                    }
                    have x != 0 by close();
                }
                have x != 0 by close();
            }
            have x != 0 by close();
            step();
        }"#;
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(
            source,
            &[(
                "id.c",
                "int id(int *p, int *q, int *r, int x) { return x; }",
            )],
        )
    });
    result.unwrap_or_else(|error| panic!("{}", error.report()));
    let visits = events.iter().filter(|event| {
        matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
    }).count();
    assert_eq!(visits, 3);
}

/// Successive scopes must release their witness names and restore both
/// resources before the next fork. Each written opening occurs once.
#[test]
fn returned_scope_partitions_reuse_each_opening() {
    use crate::surface::{
        ContractProofClaim, expand_c_claim_source, verify_c_sources, without_implicit_solve,
    };
    let sources = [("pick.c", "int pick(int *p, int *q, int z) { return 5; }")];
    let mut previous = None;
    for size in [2, 4, 8] {
        let body = (0..size)
            .map(|i| {
                format!(
                    r#"
                with(r) {{
                    let {{ x: k }} = unfold(s);
                    if k == {i} {{}} else {{}}
                    fold(s);
                }}"#
                )
            })
            .collect::<String>();
        let source = format!(
            r#"verifying "pick.c";
            resource slot(p: int32*) {{
                field x: int32;
                owns p[0..1];
                fact p[0] == x;
            }}
            int32 pick(int32* p, int32* q, int32 z) {{
                owns r: slot(p);
                owns s: slot(q);
                ensures result == 5;
            }} by {{
                step();
                if z == 0 {{ {body} }} else {{}}
                close();
            }}"#
        );
        let expanded =
            expand_c_claim_source(&source, &sources, "pick", ContractProofClaim::Grouped)
                .unwrap_or_else(|error| panic!("{error:?}"));
        assert_eq!(expanded.matches("with(r)").count(), size, "{expanded}");
        assert_eq!(expanded.matches("unfold(s)").count(), size, "{expanded}");
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            without_implicit_solve(|| verify_c_sources(&expanded, &sources))
        });
        checked.unwrap_or_else(|error| panic!("{}", error.report()));
        if let Some(before) = previous {
            assert!(work <= 3 * before, "size {size}: {before} -> {work}");
        }
        previous = Some(work);
    }
}

/// The throw proof belongs to the call. It cannot claim the shared
/// continuation of the C branch containing that call.
#[test]
fn a_private_throw_inside_a_c_arm_does_not_replay_the_outer_suffix() {
    let source = r#"verifying "call.c";
    int32 helper(int32 x) throws int32 {
        ensures result == x;
        exceptional ensures exception == 7;
    }
    int32 caller(int32 x, int32 flag) throws int32 {
        ensures result == 0;
        exceptional ensures exception == 7;
    } by {
        branch {
            true => { outcomes { returned => {} threw => { close(); } } }
            false => {}
        }
        have x == x by close();
        step();
        close();
    }"#;
    let (checked, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(
            source,
            &[(
                "call.c",
                "int helper(int x) { return x; } int caller(int x, int flag) { if (flag) { helper(x); } return 0; }",
            )],
        )
    });
    checked.unwrap_or_else(|err| panic!("{}", err.report()));
    let visits = events
        .iter()
        .filter(|event| {
            matches!(event,
        VerificationEvent::TacticFinished {tactic,..} if tactic.tactic_name == "have")
        })
        .count();
    assert_eq!(visits, 1);
}

/// The suffix costs one visit whether its predecessor is a long sequence
/// of single-survivor splits or one wide partition. Vary just the prefix
/// separately to catch accidental walks of the facts present at entry.
#[test]
fn live_scheduling_is_linear_in_siblings_and_arm_width() {
    compare_live_scheduling(2, 8);
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 2.9s for 64 splits and 64 unrelated premises"]
fn live_scheduling_with_long_histories_and_wide_arms() {
    compare_live_scheduling(8, 64);
}

fn compare_live_scheduling(few: usize, many: usize) {
    #[derive(Debug)]
    struct Work {
        total: usize,
        step: usize,
        assertion: usize,
        split: usize,
    }

    let measure = |width: usize, siblings: usize, history: usize| {
        let variants = (0..width)
            .map(|i| format!("C{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let history = (0..history)
            .map(|i| format!("requires y != {i}; "))
            .collect::<String>();
        let body = if width > 0 {
            let arms = (0..width)
                .map(|i| format!("Choice::C{i} => {{}}, "))
                .collect::<String>();
            format!("match c.model {{ {arms} }}")
        } else {
            (0..siblings)
                .map(|i| format!("if x == {i} {{ finish(); step(); }} else {{}} "))
                .collect()
        };
        let preamble = if width == 0 {
            String::new()
        } else {
            format!(
                "spec enum Choice {{ {variants} }} resource choice() {{ field model: Choice; }}"
            )
        };
        let owns = if width == 0 { "" } else { "owns c: choice();" };
        let source = format!(
            r#"verifying "id.c";
            {preamble}
            int32 id(int32 x, int32 y) {{
                {history}
                {owns}
                ensures result == x;
            }} by {{
                {body}
                have x == x by close();
                step();
                close();
            }}"#
        );
        let ((result, samples), total) = crate::instrumentation::measure_deterministic_work(|| {
            crate::instrumentation::collect_tactic_work(|| {
                crate::surface::verify_c_sources(
                    &source,
                    &[("id.c", "int id(int x, int y) { return x; }")],
                )
            })
        });
        result.unwrap_or_else(|error| panic!("{width}, {siblings}: {}", error.report()));
        let maximum = |kind: &str, expected: usize| {
            let mut sites = std::collections::BTreeSet::new();
            let mut cost = 0;
            for sample in samples.iter().filter(|s| s.tactic.tactic_name == kind) {
                assert!(
                    sites.insert(sample.tactic.source_index),
                    "repeated {kind} in {source}"
                );
                cost = cost.max(sample.work);
            }
            assert_eq!(sites.len(), expected, "{kind} in {source}");
            cost
        };
        Work {
            total,
            step: maximum("step", siblings + 1),
            assertion: maximum("have", 1),
            split: if width > 0 {
                maximum("match", 1)
            } else {
                maximum("if", siblings)
            },
        }
    };
    // Build the prelude before charging work to the first split.
    measure(0, 0, 0);
    for wide in [true, false] {
        let run = |size, history| {
            if wide {
                measure(size, 0, history)
            } else {
                measure(0, size, history)
            }
        };
        let small = run(few, 0);
        let large = run(many, 0);
        let small_history = run(few, many);
        let large_history = run(many, many);
        // Charging every previous case again at each return used to
        // increase the maximum statement charge from 30 to 86.
        for sample in [&large, &small_history, &large_history] {
            assert!(sample.step <= small.step + 4, "{small:?} -> {sample:?}");
            assert!(
                sample.assertion <= small.assertion + 4,
                "{small:?} -> {sample:?}"
            );
            if !wide {
                assert!(sample.split <= small.split + 32, "{small:?} -> {sample:?}");
            }
        }
        // The width-dependent cost of constructor coverage belongs to
        // the split itself. Unrelated input facts must not multiply it.
        assert!(
            large_history.split <= large.split + 32,
            "{large:?} -> {large_history:?}"
        );
        assert!(
            large.total <= (many / few + 1) * small.total,
            "{small:?} -> {large:?}"
        );
        assert!(
            large_history.total.saturating_sub(large.total)
                <= 2 * small_history.total.saturating_sub(small.total),
            "{small:?}, {large:?}, {small_history:?}, {large_history:?}",
        );
    }
}

/// A private suffix still owns the joins nested inside it. Leaving the
/// outer interface must not turn the remaining steps into per-leaf scripts.
#[test]
fn a_split_after_finish_checks_its_private_continuation_once() {
    use crate::surface::{
        expand_verified_function_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    let sources = [("id.c", "int id(int x, int y) { return x; }")];
    for (nested, expected) in [
        ("if y == 0 {} else {}", 1),
        (
            "if y == 0 {} else {} if y == 1 {} else {} if y == 2 {} else {}",
            1,
        ),
        (
            "have x == 0 by close(); if y == 0 { finish(); close(); } else {}",
            2,
        ),
        (
            "have x == 0 by close(); if y == 0 { finish(); close(); } else { have y != 0 by close(); }
             have y != 0 by close(); if y == 1 { finish(); close(); } else {}",
            4,
        ),
    ] {
        let source = format!(
            r#"verifying "id.c";
            int32 id(int32 x, int32 y) {{
                ensures result == x;
            }} by {{
                step();
                if x == 0 {{
                    finish();
                    {nested}
                    have x == 0 by close();
                    close();
                }} else {{}}
                close();
            }}"#
        );
        let (result, events) =
            crate::instrumentation::collect(|| verify_c_sources(&source, &sources));
        let verified = result.unwrap_or_else(|error| panic!("{}", error.report()));
        let visits = events.iter().filter(|event| {
            matches!(event, VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "have")
        }).count();
        assert_eq!(visits, expected, "{source}");
        let label = crate::surface::claim_labels::claim(&source, &sources, "ensures result == x;");
        let expanded = expand_verified_function_claim_source_by_label(&source, &verified, &label)
            .unwrap_or_else(|error| panic!("{error:?}"))
            .expect("the private proof was retained");
        without_implicit_solve(|| verify_c_sources(&expanded, &sources))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.report()));
    }
}

/// Increasing the number of successful guard paths must not multiply the
/// body, including initialization and maintenance of a nested loop.
#[test]
fn maintenance_runs_once_across_short_circuit_entries() {
    for width in [1, 2, 5] {
        let params = (0..width)
            .map(|i| format!("bool b{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let guard = (0..width)
            .map(|i| format!("b{i}"))
            .collect::<Vec<_>>()
            .join(" || ");
        let c = format!(
            "void spin({params}, bool x, bool y) {{ while ({guard}) {{ while (x || y) {{}} }} }}"
        );
        let source = format!(
            r#"verifying "spin.c";
void spin({params}, bool x, bool y) diverges {{ ensures true; }} by {{
    loop diverges {{
        invariant true;
        maintain by {{
            have true;
            loop diverges {{
                invariant true;
                initialize by {{ have true; }}
                maintain by {{ have true; step(); }}
            }}
        }}
    }}
}}"#
        );
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(&source, &[("spin.c", &c)])
        });
        result.unwrap_or_else(|error| panic!("width {width}: {}", error.report()));
        let mut visits = events
            .iter()
            .filter_map(|event| match event {
                VerificationEvent::TacticFinished { tactic, .. }
                    if matches!(tactic.tactic_name.as_str(), "step" | "have") =>
                {
                    Some(tactic.source_index)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        visits.sort_unstable();
        assert_eq!(visits, [1, 3, 4, 5], "width {width}");
    }
}
