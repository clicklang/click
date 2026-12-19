//! Spelling invariance: a proof decision depends on the kernel term, not on
//! how the author wrote it. Each case below writes one proof twice, changing
//! only names, binders, parentheses, or how a fact is cited, so both versions
//! lower to the same kernel goals and premises. Both must verify, or both must
//! be refused.

use super::*;

const INC_C: &str = "#include <stdint.h>\nint32_t inc(int32_t x) { return x + 1; }\n";
const MUL_C: &str = "#include <stdint.h>\nint32_t mul(int32_t a, int32_t b) { return a * b; }\n";

struct Respelling {
    name: &'static str,
    c_source: Option<(&'static str, &'static str)>,
    /// The proof with `{A}` standing for the part that is respelled.
    template: &'static str,
    spellings: [&'static str; 2],
    /// Whether both spellings verify; a refused pair must be refused by the
    /// proof step, not by parsing or lowering.
    verifies: bool,
}

const CASES: &[Respelling] = &[
    Respelling {
        name: "a universal binder's name",
        c_source: None,
        template: r#"
theorem t(x: Integer) {
    ensures forall ({A}: Integer) { {A} < x implies {A} + 1 <= x } by {
        intro() {
            intro() {
                close();
            }
        }
    }
}
"#,
        spellings: ["z", "q"],
        verifies: true,
    },
    Respelling {
        name: "a `have` fact cited by its name or by its text",
        c_source: None,
        template: r#"
theorem t(x: Integer) {
    ensures forall (z: Integer) { z < x implies z + 1 <= x } by {
        intro() {
            intro() {
                have hz: z + 1 > z by { close(); }
                deduce({A}, z < x);
            }
        }
    }
}
"#,
        spellings: ["hz", "z + 1 > z"],
        verifies: true,
    },
    Respelling {
        name: "a universal premise cited by name or by an alpha-renamed text",
        c_source: None,
        template: r#"
theorem t(x: Integer) {
    ensures x + 1 > x by {
        have hf: forall (j: Integer) { j + 1 > j } by { intro() { close(); } }
        deduce({A});
    }
}
"#,
        spellings: ["hf", "forall (k: Integer) { k + 1 > k }"],
        verifies: true,
    },
    Respelling {
        name: "a universal goal whose binder differs from its premise's",
        c_source: None,
        template: r#"
theorem t(x: Integer) {
    ensures forall ({A}: Integer) { {A} + 1 > {A} } by {
        have hf: forall (j: Integer) { j + 1 > j } by { intro() { close(); } }
        deduce(hf);
    }
}
"#,
        spellings: ["j", "k"],
        verifies: true,
    },
    Respelling {
        name: "an Integer parameter with or without a type ascription",
        c_source: None,
        template: r#"
theorem t(a: Integer, b: Integer) {
    requires a == b + 1;
    ensures {A} > b by {
        deduce(a == b + 1);
    }
}
"#,
        spellings: ["a", "(a : Integer)"],
        verifies: true,
    },
    Respelling {
        name: "a refused proof stays refused under a type ascription",
        c_source: None,
        template: r#"
theorem t(a: Integer) {
    ensures 0 <= {A} * a by {
        close();
    }
}
"#,
        spellings: ["a", "(a : Integer)"],
        verifies: false,
    },
    Respelling {
        name: "a precondition cited with or without parentheses",
        c_source: Some(("inc.c", INC_C)),
        template: r#"
verifying "inc.c";
int32 inc(int32 x) {
    requires x < 10;
    ensures result <= 10 by {
        step_until(function.exit);
        have x + 1 <= 10 by { deduce({A}); }
        close();
    }
}
"#,
        spellings: ["x < 10", "(x) < 10"],
        verifies: true,
    },
    Respelling {
        name: "a fixed-state fact's name",
        c_source: Some(("inc.c", INC_C)),
        template: r#"
verifying "inc.c";
int32 inc(int32 x) {
    requires x < 10;
    ensures result <= 10 by {
        step_until(function.exit);
        have {A}: x + 1 <= 10 by { deduce(x < 10); }
        have x + 2 <= 11 by { deduce({A}); }
        close();
    }
}
"#,
        spellings: ["bound", "h"],
        verifies: true,
    },
    Respelling {
        name: "a fact proved before a program step, cited by name or by text",
        c_source: Some(("inc.c", INC_C)),
        template: r#"
verifying "inc.c";
int32 inc(int32 x) {
    requires x < 10;
    ensures result <= 10 by {
        have h: x + 1 <= 10 by { deduce(x < 10); }
        step_until(function.exit);
        have x + 2 <= 11 by { deduce({A}); }
        close();
    }
}
"#,
        spellings: ["h", "x + 1 <= 10"],
        verifies: true,
    },
    Respelling {
        name: "a machine product bound cited by name or by text",
        c_source: Some(("mul.c", MUL_C)),
        template: r#"
verifying "mul.c";
int32 mul(int32 a, int32 b) {
    requires 0 <= a;
    requires a <= 100;
    requires 0 <= b;
    requires b <= 100;
    ensures result <= 10000 by {
        have ha: a <= 100 by { close(); }
        have a * b <= 10000 by { deduce({A}, b <= 100, 0 <= a, 0 <= b); }
        step_until(function.exit);
        close();
    }
}
"#,
        spellings: ["ha", "a <= 100"],
        verifies: true,
    },
];

fn outcome(case: &Respelling, spelling: &str) -> Result<(), String> {
    let source = case.template.replace("{A}", spelling);
    let c_sources: Vec<(&str, &str)> = case.c_source.into_iter().collect();
    verify_c_sources(&source, &c_sources)
        .map(|_| ())
        .map_err(|error| error.report())
}

#[test]
fn respelling_a_proof_without_changing_its_kernel_terms_keeps_its_outcome() {
    for case in CASES {
        let [first, second] = case.spellings;
        let (a, b) = (outcome(case, first), outcome(case, second));
        assert_eq!(
            a.is_ok(),
            b.is_ok(),
            "{}: `{first}` gave {a:?} but `{second}` gave {b:?}",
            case.name,
        );
        assert_eq!(
            a.is_ok(),
            case.verifies,
            "{}: unexpected outcome {a:?}",
            case.name
        );
        if let Err(message) = &a {
            assert!(
                !message.contains("syntax error") && !message.contains("could not lower"),
                "{}: refused before any proof step: {message}",
                case.name,
            );
        }
    }
}

const CLAMP_C: &str =
    "#include <stdint.h>\nint32_t clamp(int32_t x) { if (x < 10) { return x; } return 10; }\n";

/// A respelled proof whose claim must also expand: expansion reads the
/// recorded proof, so a step matched by its written text rather than its
/// kernel term can verify yet fail to expand.
struct ExpandedRespelling {
    name: &'static str,
    c_source: (&'static str, &'static str),
    template: &'static str,
    /// The claim to expand, by its unique text.
    claim: &'static str,
    spellings: &'static [&'static str],
}

const EXPANDED_CASES: &[ExpandedRespelling] = &[
    ExpandedRespelling {
        name: "a proof `if` over the C condition, read now or at entry",
        c_source: ("clamp.c", CLAMP_C),
        template: r#"
verifying "clamp.c";
int32 clamp(int32 x) {
    ensures result <= 10 by {
        if {A} {
            step_until(function.exit);
            close();
        } else {
            step_until(function.exit);
            close();
        }
    }
}
"#,
        claim: "ensures result <= 10 by {",
        spellings: &["x < 10", "at(function.entry, x) < 10", "old(x) < 10"],
    },
    ExpandedRespelling {
        name: "a fact proved before a program step, cited by name or by text",
        c_source: ("inc.c", INC_C),
        template: r#"
verifying "inc.c";
int32 inc(int32 x) {
    requires x < 10;
    ensures result <= 10 by {
        have h: x + 1 <= 10 by { deduce(x < 10); }
        step_until(function.exit);
        have x + 2 <= 11 by { deduce({A}); }
        close();
    }
}
"#,
        claim: "ensures result <= 10 by {",
        spellings: &["h", "x + 1 <= 10"],
    },
];

#[test]
fn respelling_a_proof_without_changing_its_kernel_terms_keeps_it_expandable() {
    for case in EXPANDED_CASES {
        for spelling in case.spellings {
            let source = case.template.replace("{A}", spelling);
            let c_sources = [case.c_source];
            verify_c_sources(&source, &c_sources)
                .unwrap_or_else(|error| panic!("{}: `{spelling}`: {}", case.name, error.report()));
            let label = crate::surface::claim_labels::claim(&source, &c_sources, case.claim);
            let expanded =
                crate::surface::expand_c_claim_source_by_label(&source, &c_sources, &label)
                    .unwrap_or_else(|error| {
                        panic!(
                            "{}: `{spelling}` did not expand: {}",
                            case.name,
                            error.report()
                        )
                    });
            verify_c_sources(&expanded, &c_sources).unwrap_or_else(|error| {
                panic!(
                    "{}: `{spelling}` expanded to a refused proof: {}",
                    case.name,
                    error.report()
                )
            });
        }
    }
}
