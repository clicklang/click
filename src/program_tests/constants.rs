use super::*;
use crate::languages::rust::test_support::ExtractionArtifact;
use charon_lib::{ast as a, ullbc_ast as u};

const ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/scalar-constants/constants.ullbc");
const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/scalar-constants/lib.rs");
fn decode(artifact: &ExtractionArtifact) -> Result<out::RustExport, String> {
    let sources = [("lib.rs".into(), SOURCE.to_vec())].into_iter().collect();
    decode_crate(
        &serde_json::to_vec(artifact).unwrap(),
        "lib.rs",
        SOURCE,
        artifact.crate_config.as_ref(),
        Some(&sources),
    )
}

const PROOF: &str = "verifying \"lib.rs\"; fn demo::entry::CHUNK_SIZE() -> usize { ensures result == 22208u64; } fn demo::entry() -> usize { ensures result == 22208u64; }";

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn charon_constants_verify_bodies_and_reject_assumed_values() {
    let artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
    let export = decode(&artifact).unwrap();
    let prepared = prepared_for_test(export.clone()).unwrap();
    crate::surface::ProgramVerificationSession::new_program_prepared(PROOF, &prepared).unwrap();
    assert!(
        crate::surface::ProgramVerificationSession::new_program_prepared(
            &PROOF.replace("22208u64", "22209u64"),
            &prepared
        )
        .is_err()
    );
    // Removing the real initializer must invalidate its value proof.
    let mut changed = export;
    let initializer = changed
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("_I10_CHUNK_SIZE"))
        .unwrap();
    for block in &mut initializer.mir.as_mut().unwrap().blocks {
        block.statements.clear();
        // The initializer returns its value as written.
        if let out::MirTerminator::ReturnValue { value } = &mut block.terminator {
            *value = out::Expression::UsizeInteger { value: 0 };
        }
    }
    let prepared = prepared_for_test(changed).unwrap();
    assert!(
        crate::surface::ProgramVerificationSession::new_program_prepared(PROOF, &prepared).is_err()
    );
    let mut overflowing: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
    let f = &mut overflowing.data.translated.fun_decls[a::FunDeclId::from(8)];
    let a::Body::Unstructured(body) = &mut f.body else {
        panic!()
    };
    let left = body.body[0]
        .statements
        .iter_mut()
        .find_map(|s| {
            if let u::StatementKind::Assign(_, a::Rvalue::BinaryOp(_, left, _)) = &mut s.kind {
                Some(left)
            } else {
                None
            }
        })
        .unwrap();
    *left = a::Operand::Const(a::ConstantExpr::mk_usize(u64::MAX.into()));
    let prepared = prepared_for_test(decode(&overflowing).unwrap()).unwrap();
    assert!(
        crate::surface::ProgramVerificationSession::new_program_prepared(PROOF, &prepared).is_err()
    );
}
