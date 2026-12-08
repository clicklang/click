use super::*;

fn project(name: &str) -> Project {
    let p = Project::from_fixture("design/charon-trial/into-slices");
    fs::copy(
        p.root.join(format!("{name}.click")),
        p.root.join("borrow.click"),
    )
    .unwrap();
    p
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: complete shared slice sum proof"]
fn charon_slice_into_iter_verifies_unchanged_sum() {
    assert_eq!(
        include_str!("../../design/charon-trial/into-slices/sum.rs"),
        include_str!("../../examples/rust-iterators/sum.rs")
    );
    assert_eq!(
        include_str!("../../design/charon-trial/into-slices/sum.click"),
        include_str!("../../examples/rust-iterators/sum.click")
    );
    let p = project("sum");
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(
        &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
        &prepared,
    )
    .unwrap();
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 5s in the parallel gate"]
fn charon_slice_into_iter_tools_agree_on_typed_reads_empty_inputs_and_expansion() {
    let p = project("iteration");
    let prepared = p.prepared().unwrap();
    let empty = include_str!("../../design/charon-trial/into-slices/empty.click");
    ProgramVerificationSession::new_program_prepared(empty, &prepared).unwrap();
    for command in ["profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    for claim in [
        "ensures result == old(bytes[0]);",
        "fn first_signed(values: &[i32]) -> i32 {\n    requires values.len() == 1u64;\n    views values[0..1];\n    ‸ensures result == old(values[0]);",
        "fn first_unsigned(values: &[u32]) -> u32 {\n    requires values.len() == 1u64;\n    views values[0..1];\n    ‸ensures result == old(values[0]);",
        "fn forward_signed(values: &[i32]) -> i32 {\n    requires values.len() == 1u64;\n    views values[0..1];\n    ‸ensures result == old(values[0]);",
    ] {
        assert_cli(&p, &["expand", "--claim", &p.claim(claim), "--in-place"]);
    }
    assert_cli(&p, &["verify"]);
}

#[test]
#[ignore = "requires the pinned live Charon/compiler; scripts/check.sh --charon-live"]
fn charon_slice_into_iter_live_refresh_and_rejected_mutable_or_owned_shapes() {
    for name in ["sum", "iteration"] {
        let p = project(name);
        p.refresh().unwrap();
        let prepared = p.prepared().unwrap();
        ProgramVerificationSession::new_program_prepared(
            &fs::read_to_string(p.root.join("borrow.click")).unwrap(),
            &prepared,
        )
        .unwrap();
        if name == "sum" {
            continue;
        }
        ProgramVerificationSession::new_program_prepared(
            include_str!("../../design/charon-trial/into-slices/empty.click"),
            &prepared,
        )
        .unwrap();
        for source in [
            "pub fn bad(values: &mut [i32]) { for value in values { *value = 0; } }",
            "pub fn bad(values: [u32;4])->u32 { let mut x=0; for value in values { x ^= value; } x }",
            "pub fn bad(values: &[i32]) { for value in values { *value = 0; } }",
            "pub fn bad(values: &[i32])->i32 { for &value in values.iter().rev() { return value; } 0 }",
        ] {
            fs::write(p.root.join("iteration.rs"), source).unwrap();
            let old_artifact = fs::read(p.artifact("iteration.rs")).unwrap();
            let old_lock = fs::read(p.lock_file()).unwrap();
            assert!(p.refresh().is_err(), "accepted: {source}");
            assert_eq!(fs::read(p.artifact("iteration.rs")).unwrap(), old_artifact);
            assert_eq!(fs::read(p.lock_file()).unwrap(), old_lock);
        }
        // A slice's length is a typed binding, not a generated `values_len`
        // local, so a parameter of that name no longer collides with it.
        fs::write(
            p.root.join("iteration.rs"),
            "pub fn ok(values: &[i32], values_len: usize)->i32 { for &value in values { return value; } 0 }",
        )
        .unwrap();
        p.refresh().unwrap();
    }
}
