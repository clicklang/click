use super::*;

const SOURCE: &str = include_str!("../../design/charon-trial/inline-records/borrow.click");

#[test]
#[ignore = "nightly: inline record expansion and checked replay"]
fn record_moves_and_borrows_replay_without_search() {
    replay_rust_functions(
        "inline-records",
        SOURCE,
        &[
            "append",
            "enqueue",
            "single",
            "get",
            "get_mut",
            "occupied",
            "take_at",
            "round_trip",
            "tagged",
            "retag",
            "tag_at",
            "append_copy",
        ],
    );
}

#[test]
#[ignore = "nightly: inline record contract and field mutations"]
fn a_record_loan_requires_its_owner_and_returns_the_updated_value() {
    let p = Project::from_fixture("design/charon-trial/inline-records");
    let prepared = p.prepared().unwrap();
    let refuse = |name: &str, before: &str, after: &str, reason: &str| {
        let head = format!("fn inline_records::{name}(");
        let (prefix, rest) = SOURCE.split_once(&head).unwrap();
        assert!(rest.split("\nfn ").next().unwrap().contains(before));
        let source = format!("{prefix}{head}{}", rest.replacen(before, after, 1));
        let error = verify_rust_proof_after(&source, &prepared, &head).expect_err(name);
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert!(
            report.contains(reason),
            "{name}: expected {reason}: {report}"
        );
        assert_ne!(
            error.kind(),
            click::surface::ClickErrorKind::Internal,
            "{report}"
        );
        error.kind()
    };
    let room = "requires v.len() < 18446744073709551615u64;";
    refuse("append", room, "", "18446744073709551615");
    refuse(
        "append",
        room,
        &format!("owns *v; {room}"),
        "owns Vec<inline_records::Drain>",
    );
    assert_eq!(
        refuse(
            "append",
            room,
            &format!("consumes *d; {room}"),
            "private storage cannot be an input resource"
        ),
        click::surface::ClickErrorKind::Type
    );
    let bound = "requires i < v.len();";
    for name in ["get", "get_mut"] {
        refuse(name, bound, "", "i < click::rust::vec::len");
    }
    refuse(
        "get",
        bound,
        &format!("views *v; {bound}"),
        "views Vec<inline_records::Drain>",
    );
    refuse(
        "get",
        "ensures *result == v[i];",
        "ensures aligned(result, 16);",
        "aligned",
    );
    refuse(
        "take_at",
        bound,
        &format!("owns *v; {bound}"),
        "owns Vec<inline_records::Drain>",
    );
    refuse("take_at", " and k != i", "", "forall");
    refuse(
        "single",
        "slot: old(slot)",
        "slot: Option<Box<u32>>::None",
        "Option::None",
    );
    refuse(
        "occupied",
        "selected.slot",
        "selected.missing",
        "unknown record field `missing`",
    );
    refuse(
        "tag_at",
        "tag: selected.tag",
        "tag: 0u8",
        "could not establish",
    );
}
