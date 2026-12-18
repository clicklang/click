use super::*;
use crate::languages::rust::schema::MirLocalId;
use crate::languages::rust::schema::Place;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: replay both chunk Option outcomes"]
fn chunk_option_fields_expand_and_replay() {
    use crate::languages::rust::schema::{MirStatement as S, MirTerminator};
    use crate::surface::{
        ProgramVerificationSession, expand_program_prepared_claim_source_by_label,
        without_implicit_solve_for_claim,
    };

    let mut export = decode(
        include_bytes!("../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc"),
        "chunks.rs",
        include_bytes!("../../design/charon-trial/chunks/chunks.rs"),
    )
    .unwrap();
    let mir = export
        .functions
        .iter_mut()
        .find(|f| f.name == "next_len")
        .unwrap()
        .mir
        .as_mut()
        .unwrap();

    // The ordinary importer binds the payload directly. Keep the Option
    // through the match here to exercise its lowering and tag check.
    let option = MirLocalId::from("chunk_option");
    let header = mir
        .blocks
        .iter()
        .position(|block| {
            matches!(
                block.terminator,
                MirTerminator::If {
                    condition: E::ChunkHasNext { .. },
                    ..
                }
            )
        })
        .unwrap();
    let MirTerminator::If {
        condition,
        then_target,
        else_target,
    } = mir.blocks[header].terminator.clone()
    else {
        unreachable!()
    };
    let E::ChunkHasNext { iterator } = condition else {
        unreachable!()
    };
    mir.blocks[header].statements.push(S::ChunkNext {
        iterator,
        option: Some(option.clone()),
        payload: None,
        taken: None,
    });
    mir.blocks[header].terminator = MirTerminator::If {
        condition: E::ChunkOptionTag {
            option: option.clone(),
        },
        then_target,
        else_target,
    };
    for (target, yields) in [(then_target, true), (else_target, false)] {
        let statements = &mut mir.blocks[target].statements;
        let position = statements
            .iter()
            .position(|statement| matches!(statement, S::ChunkNext { .. }))
            .unwrap();
        let S::ChunkNext { payload, taken, .. } = statements.remove(position) else {
            unreachable!()
        };
        assert_eq!(taken, Some(yields));
        if let Some(name) = payload {
            statements.insert(
                position,
                S::Assign {
                    target: E::Local { name },
                    value: E::ChunkOptionSlice {
                        option: option.clone(),
                    },
                },
            );
        } else {
            assert!(!yields);
        }
    }
    let span = mir.locals[0].span.clone();
    mir.locals.push(Place {
        name: option.clone(),
        value_type: Type::ChunkOption,
        span: span.clone(),
    });
    mir.locals
        .extend(["some", "pointer", "len"].map(|field| Place {
            name: format!("{option}_{field}").into(),
            value_type: Type::Usize,
            span: span.clone(),
        }));
    let prepared = prepared_for_test(export).unwrap();

    for (length, result) in [(3u64, 0), (4, 4)] {
        let sidecar = format!(
            "verifying \"chunks.rs\"; fn next_len(bytes: &[u8]) -> usize {{ requires bytes.len() == {length}u64; ensures result == {result}u64; }} by {{ step_until(function.exit); close(); }}"
        );
        let claim = "} ‸by {";
        let expanded = expand_program_prepared_claim_source_by_label(
            &sidecar,
            &prepared,
            &crate::surface::claim_prepared(&sidecar, &prepared, claim),
        )
        .unwrap();
        assert_ne!(expanded, sidecar);
        assert!(
            !expanded.contains("chunk_option") && !expanded.contains("<iterator option "),
            "{expanded}"
        );
        without_implicit_solve_for_claim(
            &crate::surface::claim_prepared(&expanded, &prepared, claim),
            || {
                ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
                    .map(|_| ())
                    .map_err(|error| error.to_string())
            },
        )
        .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
    }
}
