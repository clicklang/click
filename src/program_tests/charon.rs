use super::*;
use crate::languages::rust::schema::{MirStatement as S, MirTerminator as T};
use crate::languages::rust::test_support::ExtractionArtifact;
use charon_lib::ast as a;
use std::collections::BTreeMap;

const ARRAY_ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/conversions-arrays/.click/captures/arrays/arrays.rs.ullbc"
);
const ARRAY_SOURCE: &[u8] =
    include_bytes!("../../design/charon-trial/conversions-arrays/arrays.rs");
const OPERATOR_ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/assignment-operators/.click/captures/operators/operators.rs.ullbc"
);
const OPERATOR_SOURCE: &[u8] =
    include_bytes!("../../design/charon-trial/assignment-operators/operators.rs");
const ITERATION_ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/array-iteration/.click/captures/iteration/iteration.rs.ullbc"
);
const ITERATION_SOURCE: &[u8] =
    include_bytes!("../../design/charon-trial/array-iteration/iteration.rs");
const ITERATION_CLAIM: &str =
    include_str!("../../design/charon-trial/array-iteration/iteration.click");

const OWNED_ARRAY_ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/owned-array-fields/.click/captures/owned/owned.rs.ullbc"
);
const OWNED_ARRAY_SOURCE: &[u8] =
    include_bytes!("../../design/charon-trial/owned-array-fields/owned.rs");
const FIELDS_ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/array-fields/.click/captures/fields/fields.rs.ullbc");
const FIELDS_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/array-fields/fields.rs");
const NESTED_ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/nested/.click/captures/nested/nested.rs.ullbc");
const NESTED_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/nested/nested.rs");
const CHUNK_ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc");
const CHUNK_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/chunks/chunks.rs");
const SLICE_ARTIFACT: &[u8] =
    include_bytes!("../../design/charon-trial/slices/.click/captures/slices/slices.rs.ullbc");
const SLICE_SOURCE: &[u8] = include_bytes!("../../design/charon-trial/slices/slices.rs");
fn loop_array_copy_export() -> out::RustExport {
    let source = include_bytes!("../../design/charon-trial/loop-array-copy/quad.rs");
    let config: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../design/charon-trial/loop-array-copy/click.project.json"
    ))
    .unwrap();
    let config = serde_json::from_value(config["units"]["quad"]["crate"].clone()).unwrap();
    let sources = BTreeMap::from([("quad.rs".into(), source.to_vec())]);
    decode_crate(
        include_bytes!(
            "../../design/charon-trial/loop-array-copy/.click/captures/quad/quad.rs.ullbc"
        ),
        "quad.rs",
        source,
        Some(&config),
        Some(&sources),
    )
    .unwrap()
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn charon_plain_record_loop_starts_each_pass_with_fresh_storage() {
    let artifact = include_bytes!(
        "../../design/charon-trial/plain-record-loop/.click/captures/loop/loop.rs.ullbc"
    );
    let source = include_bytes!("../../design/charon-trial/plain-record-loop/loop.rs");
    let claim = include_str!("../../design/charon-trial/plain-record-loop/loop.click");
    let export = decode(artifact, "loop.rs", source).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(claim, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2s in the parallel gate"]
fn charon_loop_array_copy_requires_fresh_initialized_storage() {
    let export = loop_array_copy_export();
    let claim = include_str!("../../design/charon-trial/loop-array-copy/quad.click");
    for mutation in 0..4 {
        let mut altered = export.clone();
        let walk = altered
            .functions
            .iter_mut()
            .find(|f| f.name.ends_with("I4_walk"))
            .unwrap();
        let mir = walk.mir.as_mut().unwrap();
        let mut changed = false;
        match mutation {
            0 => {
                for block in &mut mir.blocks {
                    block.statements.retain(|s| {
                        if matches!(s, S::BeginStorage { local } if local == "array") {
                            changed = true;
                            false
                        } else {
                            true
                        }
                    });
                }
            }
            1 | 2 => {
                for block in &mut mir.blocks {
                    if let Some(index) = block.statements.iter().position(|s|
                            matches!(s, S::Assign { target: E::Local { name }, .. } if name == "array")) {
                            if mutation == 1 {
                                block.statements.remove(index);
                            } else {
                                // A second lifetime cannot retain initialized bytes
                                // or readable states from its predecessor.
                                block.statements.insert(index + 1, S::BeginStorage { local: "array".into() });
                            }
                            changed = true;
                            break;
                        }
                }
            }
            3 => {
                let array = mir.locals.iter_mut().find(|p| p.name == "array").unwrap();
                let Type::Array { length, .. } = &mut array.value_type else {
                    unreachable!()
                };
                *length = 3;
                changed = true;
            }
            _ => unreachable!(),
        }
        assert!(changed);
        let rejected = match prepared_for_test(altered) {
            Err(_) => true,
            Ok(prepared) => {
                ProgramVerificationSession::new_program_prepared(claim, &prepared).is_err()
            }
        };
        assert!(rejected, "accepted array storage mutation {mutation}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn charon_storage_restart_cannot_erase_a_drop_record() {
    let mut export = decode(
        include_bytes!(
            "../../design/charon-trial/borrowed-loop/.click/captures/loop/loop.rs.ullbc"
        ),
        "loop.rs",
        include_bytes!("../../design/charon-trial/borrowed-loop/loop.rs"),
    )
    .unwrap();
    let function = export
        .functions
        .iter_mut()
        .find(|f| f.name == "guarded_walk")
        .unwrap();
    let block = function
        .mir
        .as_mut()
        .unwrap()
        .blocks
        .iter_mut()
        .find(|b| {
            b.statements
                .iter()
                .any(|s| matches!(s, S::Initialize { .. }))
        })
        .unwrap();
    let index = block
        .statements
        .iter()
        .position(|s| matches!(s, S::Initialize { .. }))
        .unwrap();
    let constructor = block.statements[index].clone();
    let S::Initialize { target, .. } = &constructor else {
        unreachable!()
    };
    block.statements.insert(
        index + 1,
        S::BeginStorage {
            local: target.clone(),
        },
    );
    block.statements.insert(index + 2, constructor);
    let prepared = prepared_for_test(export).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            include_str!("../../design/charon-trial/borrowed-loop/loop.click"),
            &prepared,
        )
        .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: original chunk-iterator whole-sidecar proof measured at 16.9 s"]
fn charon_chunks_original_sidecar_verifies() {
    let export = decode(
        include_bytes!("../../design/charon-trial/chunks/.click/captures/chunks/chunks.rs.ullbc"),
        "chunks.rs",
        include_bytes!("../../design/charon-trial/chunks/chunks.rs"),
    )
    .unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(
        include_str!("../../design/charon-trial/chunks/chunks.click"),
        &prepared,
    )
    .unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: assignment-operator whole-sidecar proof measured at 13 s"]
fn charon_assignment_operator_source_bodies_verify() {
    let export = decode(OPERATOR_ARTIFACT, "operators.rs", OPERATOR_SOURCE).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(
        include_str!("../../design/charon-trial/assignment-operators/operators.click"),
        &prepared,
    )
    .unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn charon_shared_array_iteration_keeps_typed_state_and_both_next_edges() {
    let export = decode(ITERATION_ARTIFACT, "iteration.rs", ITERATION_SOURCE).unwrap();
    let mir = export
        .functions
        .iter()
        .find(|f| f.name == "borrowed")
        .unwrap()
        .mir
        .as_ref()
        .unwrap();
    assert!(mir.locals.iter().any(
        |l| matches!(&l.value_type, Type::SharedArrayIterator { element } if **element == Type::U32)
    ));
    assert_eq!(
        mir.blocks
            .iter()
            .filter(|b| matches!(
                b.terminator,
                T::If {
                    condition: E::SharedArrayHasNext { .. },
                    ..
                }
            ))
            .count(),
        1
    );
    assert_eq!(
        mir.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter(|s| matches!(s, S::SharedArrayNext { .. }))
            .count(),
        2
    );
    // MIR builds the iterator in a temporary and moves it into the
    // loop's; the move collapses, so the loop's local is built directly.
    let statements = || mir.blocks.iter().flat_map(|b| &b.statements);
    assert_eq!(
        statements()
            .filter(|s| matches!(s, S::SharedArrayInitialize { .. }))
            .count(),
        1
    );
    assert!(!statements().any(|s| matches!(s, S::SharedArrayMove { .. })));
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(ITERATION_CLAIM, &prepared).unwrap();
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn charon_shared_iteration_rejects_uninitialized_state() {
    // An iterator moves as a plain value, its fields; a move from a
    // consumed iterator is the compiler's to reject, as it is for a
    // range or a chunk iterator. One never built has no state to read.
    let mut export = decode(ITERATION_ARTIFACT, "iteration.rs", ITERATION_SOURCE).unwrap();
    export.functions.retain(|f| f.name == "signed");
    let mir = export.functions[0].mir.as_mut().unwrap();
    for block in &mut mir.blocks {
        block
            .statements
            .retain(|s| !matches!(s, S::SharedArrayInitialize { .. }));
    }
    let prepared = prepared_for_test(export).unwrap();
    let claim = "verifying \"iteration.rs\"; fn signed(words: &[i32; 4]) -> i32 { views words[0..4]; ensures result == old(words[0]); }";
    assert!(ProgramVerificationSession::new_program_prepared(claim, &prepared).is_err());
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn charon_array_unsize_metadata_has_bounded_work_across_lengths() {
    let export = decode(NESTED_ARTIFACT, "nested.rs", NESTED_SOURCE).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    // Standard-library initialization is fixed work, independent of the
    // array length. Warm it outside the metadata scaling measurement.
    {
        let _session = crate::kernel::VerificationSession::enter();
        crate::surface::verify_c_sources(
            "theorem warm_array_metadata_library() { ensures 0 == 0 by close(); }",
            &[],
        )
        .unwrap();
    }
    let mut samples = Vec::new();
    for (name, length) in [
        ("empty_array_len", 0),
        ("array_len", 8),
        ("medium_array_len", 1024),
        ("large_array_len", 1_000_000),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let claim = format!(
            "verifying \"nested.rs\"; fn {name}() -> usize {{ ensures result == {length}u64; }}"
        );
        let (verified, work) = crate::instrumentation::measure_deterministic_work(|| {
            ProgramVerificationSession::new_program_prepared(&claim, &prepared)
        });
        verified.unwrap();
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= 40_000)
            && samples[1..]
                .iter()
                .all(|work| work.abs_diff(samples[1]) <= 128),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5 s, it verifies the whole sidecar (2026-11-11)"]
fn charon_chunk_missing_initialization_fails_and_a_duplicate_move_copies_a_value() {
    // Under the library model an iterator is a value. One never
    // initialized is refused where it is read. A repeated move, which
    // the compiler never emits, copies the same value and is accepted:
    // the hidden-state model's liveness flag refused it, and that flag
    // went with the hidden state (`design/rust-iterators.md`).
    for duplicate in [false, true] {
        let mut export = decode(CHUNK_ARTIFACT, "chunks.rs", CHUNK_SOURCE).unwrap();
        let name = if duplicate { "walk" } else { "tail" };
        let mir = export
            .functions
            .iter_mut()
            .find(|f| f.name == name)
            .unwrap()
            .mir
            .as_mut()
            .unwrap();
        if duplicate {
            let block = mir
                .blocks
                .iter_mut()
                .find(|b| {
                    b.statements
                        .iter()
                        .any(|s| matches!(s, S::ChunkMove { .. }))
                })
                .unwrap();
            let index = block
                .statements
                .iter()
                .position(|s| matches!(s, S::ChunkMove { .. }))
                .unwrap();
            block
                .statements
                .insert(index + 1, block.statements[index].clone());
        } else {
            for block in &mut mir.blocks {
                block
                    .statements
                    .retain(|s| !matches!(s, S::ChunkInitialize { .. }));
            }
        }
        // The fixture's unit imports its iterators as library values.
        let prepared = prepared_for_test(export).unwrap();
        // The repeated move reads the iterator once more, so the loop
        // body's first byte read is one read later.
        let sidecar = include_str!("../../design/charon-trial/chunks/chunks.click");
        let sidecar = if duplicate {
            sidecar.replace("step_until(read(1).entry)", "step_until(read(2).entry)")
        } else {
            sidecar.to_string()
        };
        assert_eq!(
            ProgramVerificationSession::new_program_prepared(&sidecar, &prepared).is_err(),
            !duplicate,
            "duplicate={duplicate}"
        );
    }
}

#[test]
fn charon_identity_from_requires_the_resolved_generic_signature() {
    const ARTIFACT: &[u8] = include_bytes!(
        "../../design/charon-trial/identity-from/.click/captures/identity/identity.rs.ullbc"
    );
    const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/identity-from/identity.rs");
    let export = decode(ARTIFACT, "identity.rs", SOURCE).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    ProgramVerificationSession::new_program_prepared(
        include_str!("../../design/charon-trial/identity-from/identity.click"),
        &prepared,
    )
    .unwrap();
    for mutation in 0..6 {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
        let trait_id = artifact
            .data
            .translated
            .trait_decls
            .iter()
            .find(|tr| tr.item_meta.diagnostic_item.as_deref() == Some("From"))
            .unwrap()
            .def_id;
        let concrete = artifact
            .data
            .translated
            .fun_decls
            .iter()
            .find(|f| f.item_meta.is_local)
            .unwrap()
            .signature
            .inputs[0]
            .clone();
        let callee = artifact.data.translated.fun_decls.iter_mut()
                .find(|f| matches!(&f.src, a::FunSource::TraitImpl {trait_ref, ..} if trait_ref.id == trait_id)).unwrap();
        match mutation {
            0 => callee.signature.output = concrete,
            1 => callee.signature.inputs[0] = concrete,
            2 => callee.signature.is_unsafe = true,
            3 => callee.item_meta.is_local = true,
            4 => callee.generics.types.clear(),
            5 => callee.signature.is_variadic = true,
            _ => unreachable!(),
        }
        assert!(
            decode(
                &serde_json::to_vec(&artifact).unwrap(),
                "identity.rs",
                SOURCE
            )
            .is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn charon_array_index_bounds_remain_checked_after_normalization() {
    const CLAIM: &str = "verifying \"arrays.rs\"; fn large_array() -> u8 { ensures result == 7; }";
    let mut export = decode(ARRAY_ARTIFACT, "arrays.rs", ARRAY_SOURCE).unwrap();
    {
        let prepared = prepared_for_test(export.clone()).unwrap();
        ProgramVerificationSession::new_program_prepared(CLAIM, &prepared)
            .expect("the original in-bounds array access should verify");
    }
    let mir = export
        .functions
        .iter_mut()
        .find(|f| f.name == "large_array")
        .unwrap()
        .mir
        .as_mut()
        .unwrap();
    // Normalization substitutes the temporary into the array read, which
    // the returned value now reads directly. Mutate that index, rather
    // than looking for its removed assignment.
    fn last_index(blocks: &mut [crate::languages::rust::schema::MirBlock]) -> Option<&mut u64> {
        for block in blocks {
            let assigned = block.statements.iter_mut().filter_map(|s| match s {
                S::Assign { value, .. } => Some(value),
                _ => None,
            });
            let returned = match &mut block.terminator {
                crate::languages::rust::schema::MirTerminator::ReturnValue { value } => Some(value),
                _ => None,
            };
            for value in assigned.chain(returned) {
                if let E::Index { index, .. } = value
                    && let E::UsizeInteger { value } = index.as_mut()
                    && *value == 999_999
                {
                    return Some(value);
                }
            }
        }
        None
    }
    let index = last_index(&mut mir.blocks)
        .expect("the normalized read should retain the last in-bounds index");
    *index = 1_000_000;
    let prepared = prepared_for_test(export).unwrap();
    let error = ProgramVerificationSession::new_program_prepared(CLAIM, &prepared)
        .err()
        .expect("the out-of-bounds array access must fail");
    assert_eq!(error.kind(), crate::surface::ClickErrorKind::Proof);
    assert!(
        error.message().contains("Rust array index panic check"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn charon_borrowed_loop_rejects_missing_guard_cleanup() {
    let mut export = decode(
        include_bytes!(
            "../../design/charon-trial/borrowed-loop/.click/captures/loop/loop.rs.ullbc"
        ),
        "loop.rs",
        include_bytes!("../../design/charon-trial/borrowed-loop/loop.rs"),
    )
    .unwrap();
    let mir = export
        .functions
        .iter_mut()
        .find(|f| f.name == "guarded_walk")
        .unwrap()
        .mir
        .as_mut()
        .unwrap();
    let drop = mir
        .blocks
        .iter_mut()
        .find(|b| matches!(b.terminator, T::Drop { .. }))
        .unwrap();
    let T::Drop { target, .. } = drop.terminator else {
        unreachable!()
    };
    drop.terminator = T::Goto { target };
    let prepared = prepared_for_test(export).unwrap();
    assert!(
        ProgramVerificationSession::new_program_prepared(
            include_str!("../../design/charon-trial/borrowed-loop/loop.click"),
            &prepared
        )
        .is_err()
    );
}

mod scaling_tests {
    include!("../scaling_tests/program_tests/charon.rs");
}
