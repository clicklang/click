use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/scalar-slices/slices.click");

/// Shared and mutable slices of any integer element import as a pointer and
/// a length: indexed reads and writes owe Rust's index panic check, and a
/// slice passes to a callee whole.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5.7s in the parallel gate"]
fn charon_scalar_slices_verify_with_their_index_checks() {
    let p = Project::from_fixture("design/charon-trial/scalar-slices");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
}

// The positive suite and the false swap's bounded proof search are independent
// workloads. Give each its own normal test budget rather than aggregating both
// under one 30-second process bound. Every original case remains in the gate.
#[test]
fn charon_scalar_slices_reject_bad_indices_and_swap_claim() {
    let p = Project::from_fixture("design/charon-trial/scalar-slices");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    for (function, before, after, expected) in [
        // A write past the end of a `&mut [i64]`.
        (
            "set_at",
            "    owns *xs;\n    requires k < xs.len();\n    ensures xs[k] == v;",
            "    owns *xs;\n    ensures xs[k] == v;",
            "Rust slice index panic check",
        ),
        // A read past the end of a `&[u16]`.
        (
            "get",
            "    views *xs;\n    requires k < xs.len();\n    ensures result == xs[k];",
            "    views *xs;\n    ensures result == xs[k];",
            "Rust slice index panic check",
        ),
        // The swap moves the last element to the front, not the first.
        (
            "swap_ends",
            "    ensures xs.len() >= 2 implies xs[0] == old(xs[xs.len() - 1]);",
            "    ensures xs.len() >= 2 implies xs[0] == old(xs[0]);",
            "swap_ends",
        ),
    ] {
        assert!(SIDECAR.contains(before), "{before}");
        // The positive test above covers every function. A mutation
        // needs only its affected, independent function: rechecking unrelated
        // iteration proofs three times made this test hit CI's time bound.
        let start = SIDECAR.find(&format!("fn {function}(")).unwrap();
        let rest = &SIDECAR[start..];
        let end = rest.find("\nfn ").unwrap_or(rest.len());
        let selected = &rest[..end];
        assert!(selected.contains(before), "mutation must target {function}");
        let invalid = format!(
            "verifying \"slices.rs\";\n{}",
            selected.replacen(before, after, 1)
        );
        let error = ProgramVerificationSession::new_program_prepared(&invalid, &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{before}` -> `{after}` must fail"));
        let rendered = format!("{error:?} {error}");
        assert!(rendered.contains(expected), "{expected}: {rendered}");
    }
}

/// A range with `i32` bounds holds at most `(2^32 - 1) / 4` four-byte
/// elements, and its holder assumes that. A slice's length is a `usize`, so a
/// caller that passes part of a longer slice as such a range owes the limit.
#[test]
fn charon_a_long_slice_supplies_an_i32_range_only_within_its_limit() {
    let p = Project::new(
        "pub fn small(_s: &[u32], n: i32) -> i32 { n }\n\
         pub fn small_fits(s: &[u32]) -> i32 { small(s, 1073741823) }\n\
         pub fn small_over(s: &[u32]) -> i32 { small(s, 1073741824) }\n\
         pub fn owned(_s: &mut [u32], n: i32) -> i32 { if n <= 1073741823 { 1 } else { 2 } }\n\
         pub fn owned_fits(s: &mut [u32]) -> i32 { owned(s, 1073741823) }\n\
         pub fn owned_over(s: &mut [u32]) -> i32 { owned(s, 1073741824) }\n\
         pub fn wide(_s: &[u64], n: i32) -> i32 { if n <= 536870911 { 1 } else { 2 } }\n\
         pub fn wide_fits(s: &[u64]) -> i32 { wide(s, 536870911) }\n\
         pub fn wide_over(s: &[u64]) -> i32 { wide(s, 536870912) }\n",
    );
    p.refresh().unwrap();
    let prepared = p.prepared().unwrap();
    for (function, element, clause, claim) in [
        ("small", "&[u32]", "views", "result <= 1073741823"),
        ("owned", "&mut [u32]", "owns", "result == 1"),
        ("wide", "&[u64]", "views", "result == 1"),
    ] {
        let sidecar = |caller: &str| {
            format!(
                "verifying \"borrow.rs\";\n\
                 fn {function}(_s: {element}, n: i32) -> i32 {{ requires n >= 0; {clause} _s[0..n]; ensures {claim}; }}\n\
                 fn {function}_{caller}(s: {element}) -> i32 {{ requires s.len() == 2000000000; {clause} *s; ensures {claim}; }}\n"
            )
        };
        ProgramVerificationSession::new_program_prepared(&sidecar("fits"), &prepared)
            .unwrap_or_else(|error| panic!("{function}: {error:?}"));
        let error = ProgramVerificationSession::new_program_prepared(&sidecar("over"), &prepared)
            .err()
            .unwrap_or_else(|| panic!("`{function}` must not get a longer range"))
            .report();
        assert!(error.contains(&format!("{clause} s[0..")), "{error}");
    }
}
