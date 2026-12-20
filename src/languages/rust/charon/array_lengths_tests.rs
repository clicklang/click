use super::*;
const ARTIFACT: &[u8] = include_bytes!(
    "../../../../design/charon-trial/array-lengths/.click/captures/bounds/bounds.rs.ullbc"
);
const SOURCE: &[u8] = include_bytes!("../../../../design/charon-trial/array-lengths/bounds.rs");

#[test]
fn charon_scalar_slice_length_checks_declaration_and_instantiated_element() {
    for mutation in 0..5 {
        let mut artifact: ExtractionArtifact = serde_json::from_slice(ARTIFACT).unwrap();
        if mutation < 4 {
            let callee = artifact
                .data
                .translated
                .fun_decls
                .iter_mut()
                .find(|f| f.item_meta.lang_item == Some(LangItem::SliceLen))
                .unwrap();
            match mutation {
                0 => callee.item_meta.lang_item = None,
                1 => callee.item_meta.is_local = true,
                2 => callee.signature.is_unsafe = true,
                3 => callee.signature.inputs.clear(),
                _ => unreachable!(),
            }
        } else {
            let functions = &mut artifact.data.translated.fun_decls;
            let unsigned = functions
                .iter()
                .flat_map(|f| match &f.body {
                    a::Body::Unstructured(body) => body.body.iter().collect::<Vec<_>>(),
                    _ => vec![],
                })
                .find_map(|block| {
                    let u::TerminatorKind::Call { call, .. } = &block.terminator.kind else {
                        return None;
                    };
                    let a::FnOperand::Regular(ptr) = &call.func else {
                        return None;
                    };
                    ptr.generics
                        .types
                        .first()
                        .filter(|ty| {
                            matches!(
                                ty.kind(),
                                a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Unsigned(
                                    a::UIntTy::U32
                                )))
                            )
                        })
                        .cloned()
                })
                .unwrap();
            let mut changed = false;
            for function in functions.iter_mut() {
                let a::Body::Unstructured(body) = &mut function.body else {
                    continue;
                };
                for block in body.body.iter_mut() {
                    let u::TerminatorKind::Call { call, .. } = &mut block.terminator.kind else {
                        continue;
                    };
                    let a::FnOperand::Regular(ptr) = &mut call.func else {
                        continue;
                    };
                    if ptr.generics.types.first().is_some_and(|ty| {
                        matches!(
                            ty.kind(),
                            a::TyKind::Scalar(a::ScalarTy::Integer(a::IntegerTy::Signed(
                                a::IntTy::I32
                            )))
                        )
                    }) {
                        ptr.generics.types[0] = unsigned.clone();
                        changed = true;
                    }
                }
            }
            assert!(changed);
        }
        assert!(decode(&serde_json::to_vec(&artifact).unwrap(), "bounds.rs", SOURCE).is_err());
    }
}
