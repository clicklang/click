use super::*;
use crate::languages::rust::schema::MirTerminator as T;
#[cfg(not(feature = "fast-gate"))]
use crate::surface::ProgramVerificationSession;

const ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/split-slices/.click/captures/split/split.rs.ullbc");
const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/split-slices/split.rs");
const CLAIM: &str = include_str!("../../design/charon-trial/split-slices/split.click");
const MUTABLE_ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/split-slices/.click/captures/mutable/mutable.rs.ullbc"
);
const MUTABLE_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/split-slices/mutable.rs");
#[cfg(not(feature = "fast-gate"))]
const MUTABLE_CLAIM: &str = include_str!("../../design/charon-trial/split-slices/mutable.click");

const WIDTHS_ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/split-slices/.click/captures/widths/widths.rs.ullbc");
const WIDTHS_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/split-slices/widths.rs");
#[cfg(not(feature = "fast-gate"))]
const WIDTHS_CLAIM: &str = include_str!("../../design/charon-trial/split-slices/widths.click");
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn charon_split_at_preserves_both_shared_slices_and_original_proofs() {
    assert_eq!(
        SOURCE,
        include_bytes!("../../examples/rust-split-at/split.rs")
    );
    assert_eq!(
        CLAIM,
        include_str!("../../examples/rust-split-at/split.click")
    );
    let export = decode(ARTIFACT, "split.rs", SOURCE).unwrap();
    // The split is a call of the library's `slice::split_at<u8>`, whose
    // contract returns the pair, and the destructured halves are its
    // components.
    let split_at = export
        .functions
        .iter()
        .find(|f| f.core_method.as_deref() == Some("slice::split_at"))
        .unwrap();
    assert!(split_at.external);
    assert_eq!(
        split_at.return_type,
        Type::Tuple {
            components: vec![Type::slice_ref(Type::U8, false); 2]
        }
    );
    for f in export.functions.iter().filter(|f| !f.external) {
        let mir = f.mir.as_ref().unwrap();
        assert!(
            mir.blocks.iter().any(|b| matches!(&b.terminator,
                T::Call { function, .. } if function.source_name() == Some(split_at.name.as_str()))),
            "{} does not call the library split",
            f.name
        );
        for name in ["left", "right"] {
            assert!(
                mir.locals
                    .iter()
                    .any(|p| p.name == name && p.value_type == (Type::slice_ref(Type::U8, false))),
                "{}: {name}",
                f.name
            );
        }
    }
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(CLAIM, &prepared).unwrap();
    // A shared slice parameter views its elements from its type, so the
    // written `views` clause is not what makes the claim hold.
    for bad in [
        CLAIM.replace("requires mid <= bytes.len();", ""),
        CLAIM.replace("ensures result == mid;", "ensures result != mid;"),
        CLAIM.replace(
            "ensures result == bytes[mid];",
            "ensures result != bytes[mid];",
        ),
    ] {
        assert!(
            ProgramVerificationSession::new_program_prepared(&bad, &prepared).is_err(),
            "{bad}"
        );
    }
}

/// Writes through both halves, directly and by lending each to a callee,
/// prove the receiver's contents; false claims about them are refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.3s in a debug test build"]
fn charon_split_at_mut_writes_through_both_halves() {
    let export = decode(MUTABLE_ARTIFACT, "mutable.rs", MUTABLE_SOURCE).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(MUTABLE_CLAIM, &prepared).unwrap();
    for (correct, incorrect) in [
        ("ensures bytes[mid] == 2;", "ensures bytes[mid] == 1;"),
        ("ensures bytes[0] == 3;", "ensures bytes[0] == 4;"),
        (
            "ensures result == old(bytes[0]);",
            "ensures result == old(bytes[mid]);",
        ),
        (
            "ensures result == (bytes[..mid], bytes[mid..]);",
            "ensures result == (bytes[mid..], bytes[..mid]);",
        ),
        (
            "fn write_halves(bytes: &mut [u8], mid: usize) {\n    requires 0u64 < mid;",
            "fn write_halves(bytes: &mut [u8], mid: usize) {",
        ),
        (
            "-> (&mut [u8], &mut [u8]) {\n    requires mid <= bytes.len();",
            "-> (&mut [u8], &mut [u8]) {",
        ),
    ] {
        assert_eq!(MUTABLE_CLAIM.matches(correct).count(), 1, "{correct}");
        let bad = MUTABLE_CLAIM.replace(correct, incorrect);
        assert!(
            ProgramVerificationSession::new_program_prepared(&bad, &prepared).is_err(),
            "{bad}"
        );
    }
}

/// Reads of both halves' lengths and elements and writes through a mutable
/// half, directly, retained and lent to a callee, prove the receiver's
/// values at `u32` and `i64`; false claims about them are refused.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies thirteen proofs"]
fn charon_split_at_other_widths_prove_values() {
    let export = decode(WIDTHS_ARTIFACT, "widths.rs", WIDTHS_SOURCE).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(WIDTHS_CLAIM, &prepared).unwrap();
    for (correct, incorrect) in [
        ("ensures result == words.len();", "ensures result == mid;"),
        (
            "ensures result == (words[0] ^ words[mid]);",
            "ensures result == words[0];",
        ),
        (
            "ensures result == words[mid];",
            "ensures result == words[0];",
        ),
        (
            "ensures values[mid] == 9i64;",
            "ensures values[mid] == -1i64;",
        ),
        ("ensures result == 3i64;", "ensures result == 7i64;"),
        (
            "ensures values[mid] == -4i64;",
            "ensures values[mid] == 3i64;",
        ),
        (
            "ensures values[mid] == 7i64;",
            "ensures values[mid] == 8i64;",
        ),
        (
            "ensures values[mid] == 5i64;",
            "ensures values[mid] == 6i64;",
        ),
        (
            "ensures result == old(values[0]);",
            "ensures result == old(values[mid]);",
        ),
        (
            "ensures result == (words[..mid], words[mid..]);",
            "ensures result == (words[mid..], words[..mid]);",
        ),
        (
            "fn signed_pair(values: &mut [i64], mid: usize) -> (&mut [i64], &mut [i64]) {\n    requires mid <= values.len();",
            "fn signed_pair(values: &mut [i64], mid: usize) -> (&mut [i64], &mut [i64]) {",
        ),
    ] {
        assert_eq!(WIDTHS_CLAIM.matches(correct).count(), 1, "{correct}");
        let bad = WIDTHS_CLAIM.replace(correct, incorrect);
        assert!(
            ProgramVerificationSession::new_program_prepared(&bad, &prepared).is_err(),
            "{bad}"
        );
    }
}

mod scaling_tests {
    include!("../scaling_tests/program_tests/split_slices_tests.rs");
}
