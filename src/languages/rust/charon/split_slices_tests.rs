use super::*;

const ARTIFACT: &[u8] = include_bytes!(
    "../../../../design/charon-trial/split-slices/.click/captures/split/split.rs.ullbc"
);
const SOURCE: &[u8] = include_bytes!("../../../../design/charon-trial/split-slices/split.rs");
const MUTABLE_ARTIFACT: &[u8] = include_bytes!(
    "../../../../design/charon-trial/split-slices/.click/captures/mutable/mutable.rs.ullbc"
);
const MUTABLE_SOURCE: &[u8] =
    include_bytes!("../../../../design/charon-trial/split-slices/mutable.rs");

#[test]
fn charon_split_at_rejects_forged_declarations_and_tuple_projections() {
    for mutation in 0..13 {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
        let krate = &mut artifact.data.translated;
        let id = krate.fun_decls.iter_indexed().find(|(_, f)| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "split_at")).unwrap().0;
        match mutation {
            0 => {
                krate.fun_decls[id].item_meta.name.name[0] =
                    a::PathElem::Ident("fake".into(), a::Disambiguator::ZERO)
            }
            1 => krate.fun_decls[id].signature.is_unsafe = true,
            2 => krate.fun_decls[id].signature.is_variadic = true,
            3 => krate.fun_decls[id].generics.types.clear(),
            4 => krate.fun_decls[id].signature.inputs.swap(0, 1),
            5 => krate.fun_decls[id].signature.output.with_kind_mut(|kind| {
                let a::TyKind::Adt(r) = kind else { panic!() };
                r.builtin = None;
            }),
            6 => krate.fun_decls[id].signature.output.with_kind_mut(|kind| {
                let a::TyKind::Adt(r) = kind else { panic!() };
                r.generics.types[1].with_kind_mut(|kind| {
                    let a::TyKind::Ref(_, _, mutability) = kind else {
                        panic!()
                    };
                    *mutability = a::RefKind::Mut;
                });
            }),
            7..=9 | 12 => {
                let a::Body::Unstructured(body) = &mut krate.fun_decls[a::FunDeclId::ZERO].body
                else {
                    panic!()
                };
                let u::TerminatorKind::Call { call, .. } =
                    &mut body.body[u::BlockId::ZERO].terminator.kind
                else {
                    panic!()
                };
                match mutation {
                    7 => call.safety = a::CallSafety::Unsafe,
                    8 => call.args.swap(0, 1),
                    12 => {
                        let a::FnOperand::Regular(ptr) = &mut call.func else {
                            panic!()
                        };
                        ptr.generics.regions.clear();
                    }
                    9 => {
                        let a::FnOperand::Regular(ptr) = &mut call.func else {
                            panic!()
                        };
                        ptr.generics.types.clear();
                    }
                    _ => unreachable!(),
                }
            }
            10..=11 => {
                let a::Body::Unstructured(body) = &mut krate.fun_decls[a::FunDeclId::ZERO].body
                else {
                    panic!()
                };
                let mut changed = false;
                for s in body.body.iter_mut().flat_map(|b| &mut b.statements) {
                    let u::StatementKind::Assign(_, a::Rvalue::Use(a::Operand::Copy(p), _)) =
                        &mut s.kind
                    else {
                        continue;
                    };
                    let a::PlaceKind::Projection(_, a::ProjectionElem::Field(_, field)) =
                        &mut p.kind
                    else {
                        continue;
                    };
                    if mutation == 10 {
                        *field = a::FieldId::from_usize(2);
                    } else {
                        p.ty.with_kind_mut(|kind| {
                            let a::TyKind::Ref(_, _, mutability) = kind else {
                                panic!()
                            };
                            *mutability = a::RefKind::Mut;
                        });
                    }
                    changed = true;
                    break;
                }
                assert!(changed);
            }
            _ => unreachable!(),
        }
        assert!(
            decode(&serde_json::to_vec(&artifact).unwrap(), "split.rs", SOURCE).is_err(),
            "mutation {mutation}"
        );
    }
}

/// `split_at_mut` on a mutable byte slice calls the library's
/// `slice::split_at_mut<u8>`, whose contract returns the pair of mutable
/// halves; destructured, they are `&mut [u8]` locals.
#[test]
fn charon_split_at_mut_calls_the_library_split() {
    let export = decode(MUTABLE_ARTIFACT, "mutable.rs", MUTABLE_SOURCE).unwrap();
    let split_at_mut = export
        .functions
        .iter()
        .find(|f| f.core_method.as_deref() == Some("slice::split_at_mut"))
        .unwrap();
    assert!(split_at_mut.external);
    let half = Type::ByteSlice { mutable: true };
    assert_eq!(
        split_at_mut.return_type,
        Type::Tuple {
            components: vec![half.clone(); 2]
        }
    );
    assert_eq!(split_at_mut.parameters[0].value_type, half);
    for name in ["write_halves", "lend_halves"] {
        let f = export
            .functions
            .iter()
            .find(|f| f.name.ends_with(name))
            .unwrap();
        let mir = f.mir.as_ref().unwrap();
        for local in ["left", "right"] {
            assert!(
                mir.locals
                    .iter()
                    .any(|p| p.name == local && p.value_type == half),
                "{name}: {local}"
            );
        }
    }
    // A `split_at_mut` declared over a shared receiver is not the core
    // method.
    let mut artifact: ExtractionArtifact = serde_json::from_slice(MUTABLE_ARTIFACT).unwrap();
    let krate = &mut artifact.data.translated;
    let id = krate
        .fun_decls
        .iter_indexed()
        .find(|(_, f)| matches!(f.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "split_at_mut"))
        .unwrap()
        .0;
    krate.fun_decls[id].signature.inputs[0].with_kind_mut(|kind| {
        let a::TyKind::Ref(_, _, mutability) = kind else {
            panic!()
        };
        *mutability = a::RefKind::Shared;
    });
    assert!(
        decode(
            &serde_json::to_vec(&artifact).unwrap(),
            "mutable.rs",
            MUTABLE_SOURCE
        )
        .is_err()
    );
}

const WIDTHS_ARTIFACT: &[u8] = include_bytes!(
    "../../../../design/charon-trial/split-slices/.click/captures/widths/widths.rs.ullbc"
);
const WIDTHS_SOURCE: &[u8] =
    include_bytes!("../../../../design/charon-trial/split-slices/widths.rs");

/// The split call of `word_halves`, the first function of `widths.rs`.
fn first_split_call(krate: &mut a::TranslatedCrate) -> &mut a::Call {
    let a::Body::Unstructured(body) = &mut krate.fun_decls[a::FunDeclId::ZERO].body else {
        panic!()
    };
    let u::TerminatorKind::Call { call, .. } = &mut body.body[u::BlockId::ZERO].terminator.kind
    else {
        panic!()
    };
    call
}

/// A split of a `&[u32]` or a `&mut [i64]` calls the library's split at
/// that element, `slice::split_at<u32>` or `slice::split_at_mut<i64>`, its
/// halves are slices of that element, and the bodies reading and writing
/// through them lower. A forged call at a non-integer element, or at an
/// element other than the receiver's, is refused.
#[test]
fn charon_split_at_splits_slices_of_other_widths() {
    let export = decode(WIDTHS_ARTIFACT, "widths.rs", WIDTHS_SOURCE).unwrap();
    for (core_method, element, mutable) in [
        ("slice::split_at", Type::U32, false),
        ("slice::split_at_mut", Type::I64, true),
    ] {
        let half = Type::ScalarSlice {
            element: Box::new(element),
            mutable,
        };
        let split = export
            .functions
            .iter()
            .find(|f| f.core_method.as_deref() == Some(core_method))
            .unwrap_or_else(|| panic!("{core_method}"));
        assert!(split.external);
        assert_eq!(
            split.return_type,
            Type::Tuple {
                components: vec![half.clone(); 2]
            }
        );
        assert_eq!(split.parameters[0].value_type, half);
    }
    super::super::import::prepared_for_test(export).unwrap();
    for (element, message) in [
        (
            a::TyKind::Scalar(a::ScalarTy::Bool),
            "split_at of a slice of other than integers",
        ),
        (
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(a::UIntTy::U64))),
            "split_at argument types",
        ),
    ] {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(WIDTHS_ARTIFACT).unwrap();
        let call = first_split_call(&mut artifact.data.translated);
        let a::FnOperand::Regular(ptr) = &mut call.func else {
            panic!()
        };
        assert!(matches!(
            ptr.generics.types[0].kind(),
            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(a::UIntTy::U32)))
        ));
        ptr.generics.types[0].with_kind_mut(|kind| *kind = element.clone());
        let error = decode(
            &serde_json::to_vec(&artifact).unwrap(),
            "widths.rs",
            WIDTHS_SOURCE,
        )
        .unwrap_err();
        assert!(error.contains(message), "{message}: {error}");
    }
}
