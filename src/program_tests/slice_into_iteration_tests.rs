use super::*;
use crate::languages::rust::schema::{MirStatement as S, MirTerminator as T};
#[cfg(not(feature = "fast-gate"))]
use crate::surface::ProgramVerificationSession;

const ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/into-slices/.click/captures/iteration/iteration.rs.ullbc"
);
const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/into-slices/iteration.rs");
const CLAIM: &str = include_str!("../../design/charon-trial/into-slices/iteration.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn charon_slice_into_iter_preserves_actual_typed_state_and_checked_reads() {
    let export = decode(ARTIFACT, "iteration.rs", SOURCE).unwrap();
    for function in export
        .functions
        .iter()
        .filter(|f| f.name.starts_with("first_"))
    {
        let mir = function.mir.as_ref().unwrap();
        assert_eq!(
            mir.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter(|s| matches!(s, S::SharedArrayInitialize { .. }))
                .count(),
            1
        );
        assert!(
            mir.locals
                .iter()
                .any(|local| matches!(local.value_type, Type::SharedArrayIterator { .. }))
        );
        assert!(!mir.locals.iter().any(|local| {
            local
                .name
                .source_name()
                .is_some_and(|name| name.contains("processed"))
        }));
        assert!(mir.blocks.iter().any(|b| matches!(
            &b.terminator,
            T::If {
                condition: E::SharedArrayHasNext { .. },
                ..
            }
        )));
    }
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(CLAIM, &prepared).unwrap();
    let empty = include_str!("../../design/charon-trial/into-slices/empty.click");
    ProgramVerificationSession::new_program_prepared(empty, &prepared).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            &empty.replace("result == 0u32", "result == 1u32"),
            &prepared
        )
        .is_err()
    );
    for bad in [
        CLAIM.replace(
            "ensures result == old(bytes[0]);",
            "ensures result != old(bytes[0]);",
        ),
        CLAIM.replace("views bytes[0..1];", "views bytes[0..0];"),
        CLAIM.replace("views values[0..1];", "views values[0..0];"),
    ] {
        assert_ne!(bad, CLAIM);
        assert!(ProgramVerificationSession::new_program_prepared(&bad, &prepared).is_err());
    }
}

mod scaling_tests {
    include!("../scaling_tests/program_tests/slice_into_iteration_tests.rs");
}
