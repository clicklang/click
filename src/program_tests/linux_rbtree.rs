use crate::{languages::c::linux_rbtree_fixture::*, project};

/// The committed contracts against the pinned Linux `lib/rbtree.c` translation
/// unit verify offline from the locked artifact without invoking GCC.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies pinned lib/rbtree.c contracts offline"]
fn linux_rbtree_locked_contracts_verify_offline() {
    let manifest = manifest();
    let sidecars = [
        ("rbtree_link.click", 1usize),
        ("rbtree_helpers.click", 12usize),
        ("rbtree_postorder.click", 19usize),
        ("rbtree_replace.click", 5usize),
        ("rbtree_rotate.click", 2usize),
        ("rbtree_traversal.click", 13usize),
        ("rbtree_insert_helpers.click", 7usize),
        ("rbtree_insert.click", 28usize),
        ("rbtree_erase_callbacks.click", 7usize),
        ("rbtree_change_child.click", 1usize),
        ("rbtree_erase_augmented.click", 4usize),
        ("rbtree_erase_color.click", 48usize),
        ("rbtree_erase.click", 3usize),
    ];
    let layout = import_layout(
        &manifest,
        &[
            SIDECAR,
            "rbtree_base.click",
            "rbtree_model.click",
            "rbtree_context_depth.click",
            "rbtree_erase_splice.click",
            "rbtree_erase_root.click",
            "rbtree_erase_child.click",
            "rbtree_erase_one_child.click",
            "rbtree_spine_model.click",
            "rbtree_spine_resources.click",
            "rbtree_refold_to_root.click",
            "rbtree_link.click",
            "rbtree_helpers.click",
            "rbtree_postorder.click",
            "rbtree_replace.click",
            "rbtree_rotate.click",
            "rbtree_traversal.click",
            "rbtree_insert_helpers.click",
            "rbtree_insert.click",
            "rbtree_erase_callbacks.click",
            "rbtree_change_child.click",
            "rbtree_erase_augmented.click",
            "rbtree_erase_color.click",
            "rbtree_erase.click",
            project::FILE_NAME,
            project::LOCK_NAME,
            ARTIFACT,
        ],
    );
    let root = layout.0.clone();
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            for (name, expected_proofs) in sidecars {
                let sidecar = root.join(name);
                let (_, project, inputs) =
                    crate::inputs::load_sidecar_inputs_for_verify(&sidecar, None, true)
                        .unwrap_or_else(|error| panic!("load `{name}` offline: {error}"));
                let (summary, verified) =
                    crate::surface::verify_project_with_summary(&project, &inputs.program_inputs())
                        .unwrap_or_else(|error| panic!("prepare `{name}`: {}", error.report()));
                verified.unwrap_or_else(|error| panic!("verify `{name}`: {}", error.report()));
                assert_eq!(
                    summary.selected_proof_count, expected_proofs,
                    "unexpected selected proof count in `{name}`"
                );
            }
        })
        .expect("spawn offline pinned rbtree verification")
        .join()
        .expect("offline pinned rbtree verification finishes");
}
