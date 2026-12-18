use super::*;
use crate::languages::rust::test_support::ExtractionArtifact;

const ARTIFACT: &[u8] = include_bytes!("../../design/charon-trial/constructors/constructors.ullbc");
const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/constructors/lib.rs");
fn decode_fixture(artifact: &ExtractionArtifact) -> Result<out::RustExport, String> {
    let sources = [("lib.rs".into(), SOURCE.to_vec())].into_iter().collect();
    decode_crate(
        &serde_json::to_vec(artifact).unwrap(),
        "lib.rs",
        SOURCE,
        artifact.crate_config.as_ref(),
        Some(&sources),
    )
}

#[test]
fn charon_default_executes_body_and_checks_resolved_identity() {
    let artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
    let export = decode_fixture(&artifact).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    let proof = "verifying \"lib.rs\"; impl Default for demo::Value { fn default() -> demo::Value { ensures result.a == 1u32; ensures result.b == 0u32; } } impl demo::Value { fn new() -> demo::Value { ensures result.a == 1u32; ensures result.b == 0u32; } } fn demo::entry() -> u32 { ensures result == 1u32; }";
    crate::surface::ProgramVerificationSession::new_program_prepared(proof, &prepared).unwrap();
    assert!(
        crate::surface::ProgramVerificationSession::new_program_prepared(
            &proof.replace("1u32", "0u32"),
            &prepared
        )
        .is_err()
    );
    // A `default` that never initializes its result is refused. A
    // duplicated move, which the compiler never emits, is not checked:
    // rustc decides which values are live.
    let artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
    let mut export = decode_fixture(&artifact).unwrap();
    let f = export
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("_default"))
        .unwrap();
    for block in &mut f.mir.as_mut().unwrap().blocks {
        block.statements.clear();
    }
    let prepared = prepared_for_test(export).unwrap();
    assert!(
        crate::surface::ProgramVerificationSession::new_program_prepared(proof, &prepared).is_err()
    );
}
