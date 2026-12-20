use super::*;

const ARTIFACT: &[u8] = include_bytes!(
    "../../../../design/charon-trial/into-slices/.click/captures/iteration/iteration.rs.ullbc"
);
const SOURCE: &[u8] = include_bytes!("../../../../design/charon-trial/into-slices/iteration.rs");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn charon_slice_into_iter_rejects_forged_identity_mutability_and_instantiation() {
    for mutation in 0..12 {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
        let different_element = artifact
            .data
            .translated
            .fun_decls
            .iter()
            .find(|f| {
                f.item_meta.is_local
                    && matches!(
                        f.signature.output.kind(),
                        a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(
                            a::UIntTy::U32
                        )))
                    )
            })
            .unwrap()
            .signature
            .output
            .clone();
        let callee = artifact.data.translated.fun_decls.iter_mut()
            .find(|f| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "into_iter"))
            .unwrap();
        let callee_id = callee.def_id;
        let a::FunSource::TraitImpl {
            trait_ref,
            impl_ref,
            ..
        } = &callee.src
        else {
            panic!()
        };
        let trait_id = trait_ref.id;
        let impl_id = impl_ref.id;
        match mutation {
            0 => callee.item_meta.is_local = true,
            1 => callee.signature.is_unsafe = true,
            2 => callee.signature.inputs[0].with_kind_mut(|kind| {
                let a::TyKind::Ref(_, _, mutable) = kind else {
                    panic!()
                };
                *mutable = a::RefKind::Mut;
            }),
            3 => callee.signature.output = callee.signature.inputs[0].clone(),
            4 => {
                artifact.data.translated.trait_decls[trait_id]
                    .item_meta
                    .diagnostic_item = Some("Lookalike".into())
            }
            5 => artifact.data.translated.trait_impls[impl_id].is_negative = true,
            6 => {
                artifact.data.translated.trait_impls[impl_id]
                    .item_meta
                    .name
                    .name[0] = a::PathElem::Ident("impostor".into(), a::Disambiguator::ZERO);
                callee.item_meta.name.name[0] =
                    a::PathElem::Ident("impostor".into(), a::Disambiguator::ZERO);
            }
            7 => callee.generics.types.clear(),
            8 => artifact.data.translated.trait_impls[impl_id]
                .impl_trait
                .generics
                .types[0]
                .with_kind_mut(|kind| {
                    let a::TyKind::Ref(_, _, mutable) = kind else {
                        panic!()
                    };
                    *mutable = a::RefKind::Mut;
                }),
            9..=11 => {
                let mut changed = false;
                'functions: for f in artifact.data.translated.fun_decls.iter_mut() {
                    let a::Body::Unstructured(body) = &mut f.body else {
                        continue;
                    };
                    for block in body.body.iter_mut() {
                        let u::TerminatorKind::Call { call, .. } = &mut block.terminator.kind
                        else {
                            continue;
                        };
                        let a::FnOperand::Regular(ptr) = &mut call.func else {
                            continue;
                        };
                        let selected = match ptr.kind.as_ref() {
                            a::FnPtrKind::Fun(id) => *id == callee_id,
                            a::FnPtrKind::Trait(tr, _) => {
                                matches!(&tr.kind, a::TraitRefKind::TraitImpl(r) if r.id == impl_id)
                            }
                        };
                        if !selected {
                            continue;
                        }
                        match mutation {
                            9 => ptr.generics.types[0] = different_element.clone(),
                            10 => {
                                let (a::Operand::Copy(place) | a::Operand::Move(place)) =
                                    &mut call.args[0]
                                else {
                                    panic!()
                                };
                                place.ty.with_kind_mut(|kind| {
                                    let a::TyKind::Ref(_, _, mutable) = kind else {
                                        panic!()
                                    };
                                    *mutable = a::RefKind::Mut;
                                });
                            }
                            11 => call.safety = a::CallSafety::Unsafe,
                            _ => unreachable!(),
                        }
                        changed = true;
                        break 'functions;
                    }
                }
                assert!(changed);
            }
            _ => unreachable!(),
        }
        assert!(
            decode(
                &serde_json::to_vec(&artifact).unwrap(),
                "iteration.rs",
                SOURCE
            )
            .is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn charon_slice_into_iter_reborrow_requires_matching_pointer_and_metadata() {
    let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
    let function = artifact.data.translated.fun_decls.iter_mut()
        .find(|f| f.item_meta.is_local && matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "forward_signed"))
        .unwrap();
    let a::Body::Unstructured(body) = &mut function.body else {
        panic!()
    };
    let mut changed = false;
    for statement in body.body.iter_mut().flat_map(|b| &mut b.statements) {
        let u::StatementKind::Assign(target, a::Rvalue::Ref { ptr_metadata, .. }) =
            &mut statement.kind
        else {
            continue;
        };
        let (a::Operand::Copy(metadata) | a::Operand::Move(metadata)) = ptr_metadata else {
            panic!()
        };
        let a::PlaceKind::Projection(base, a::ProjectionElem::PtrMetadata) = &mut metadata.kind
        else {
            panic!()
        };
        **base = target.clone();
        changed = true;
        break;
    }
    assert!(changed);
    let error = decode(
        &serde_json::to_vec(&artifact).unwrap(),
        "iteration.rs",
        SOURCE,
    )
    .unwrap_err();
    assert!(
        error.contains("slice reborrow pointer/metadata/type mismatch"),
        "{error}"
    );
}
