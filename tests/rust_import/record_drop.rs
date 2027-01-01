use super::*;

#[cfg(not(feature = "fast-gate"))]
const RECORDS: &str = include_str!("../../design/charon-trial/record-drop/records.click");

/// The two slots of Bucket<K, V> are used differently. Following the box
/// argument of V through its vector would select spurious record glue.
#[test]
fn record_cleanup_uses_the_declaration_and_its_inline_fields() {
    use click::languages::rust::{
        names::{display_rust_names, split_type_arguments},
        schema::RecordDrop,
    };

    let p = Project::from_fixture("design/charon-trial/record-drop");
    let prepared = p.prepared_as("records.rs");
    let export = prepared.export();
    let selected = |name: &str| {
        export
            .records
            .iter()
            .find(|r| display_rust_names(&r.name) == name)
            .unwrap_or_else(|| panic!("missing {name}"))
            .destructor
    };
    assert_eq!(selected("record_drop::Archive"), RecordDrop::Value);
    assert_eq!(selected("record_drop::Queue<T>"), RecordDrop::Value);
    assert_eq!(
        selected("record_drop::Inline"),
        RecordDrop::Glue { has_drop: false }
    );
    // The caller, Drop implementation and compiler glue each bind a
    // different Copy parameter. A direct drop still selects the method
    // alone, even when the glue is available for an owned contract.
    let guards = export.records.iter().filter(|r| {
        let (base, _) = split_type_arguments(&r.name);
        display_rust_names(&base) == "record_drop::Guard"
    });
    assert_eq!(
        guards.map(|r| r.destructor).collect::<Vec<_>>(),
        [RecordDrop::Method; 3]
    );
    for name in [
        "record_drop::Batch<T>",
        "record_drop::Batch<U>",
        "record_drop::Batch<V>",
        "record_drop::Batch<Box<u32>>",
        "record_drop::Drain",
        "record_drop::Log",
        "record_drop::Pair<T>",
    ] {
        assert_eq!(
            selected(name),
            RecordDrop::Glue { has_drop: true },
            "{name}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: record destructor contract mutations"]
fn a_record_drop_needs_both_contracts_and_consumes_the_current_fields() {
    let p = Project::from_fixture("design/charon-trial/record-drop");
    let prepared = p.prepared_as("records.rs");
    let refused = |invalid: &str, head: &str, expected: &str| {
        assert_ne!(invalid, RECORDS);
        let error = verify_rust_proof_after(invalid, &prepared, head)
            .expect_err("a dropped field must satisfy its contract exactly once");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        assert!(report.contains(expected), "{head}: {report}");
    };
    let method = RECORDS.find("impl Drop for record_drop::Drain").unwrap();
    let glue = RECORDS
        .find("impl Destruct for record_drop::Drain")
        .unwrap();
    let caller = RECORDS.find("fn record_drop::clear").unwrap();
    refused(
        &RECORDS.replace(&RECORDS[method..glue], ""),
        "impl Destruct for record_drop::Drain {\n    fn drop_glue",
        "cannot execute call to `<record_drop::Drain as Drop>::drop`",
    );
    refused(
        &RECORDS.replace(&RECORDS[glue..caller], ""),
        "fn record_drop::clear",
        "cannot execute call to `<record_drop::Drain as Destruct>::drop_glue`",
    );
    for (head, clause, replacement, expected) in [
        (
            "fn record_drop::queue<T>",
            "requires Destruct::ready<record_drop::Cleanup<T>>(head);",
            "",
            "mem::drop<record_drop::Queue<T>>",
        ),
        (
            "fn record_drop::queue<T>",
            "requires Destruct::ready<record_drop::Payload<T>>(tail);",
            "",
            "mem::drop<record_drop::Queue<T>>",
        ),
        (
            "impl<T> Destruct for record_drop::Pair<T> {\n    fn drop_glue",
            "requires Destruct::ready<record_drop::Cleanup<T>>(self.first);",
            "",
            "<record_drop::Cleanup<T> as Destruct>::drop_glue",
        ),
        (
            "impl<T> Destruct for record_drop::Batch<T> {\n    fn drop_glue",
            "requires self.state == 0u32;",
            "",
            "as Drop>::drop",
        ),
        (
            "fn record_drop::discard<V>",
            "requires Destruct::ready<record_drop::Payload<V>>(contents);",
            "",
            "as Destruct>::drop_glue",
        ),
        (
            "fn record_drop::wrapped",
            "consumes Vec<u32>(values);",
            "owns Vec<u32>(values);",
            "missing resource fact",
        ),
        (
            "fn record_drop::archive",
            "consumes record_drop::Bucket",
            "owns record_drop::Bucket",
            "missing resource fact",
        ),
        (
            "fn record_drop::inline",
            "consumes record_drop::Bucket",
            "owns record_drop::Bucket",
            "missing resource fact",
        ),
        (
            "impl Destruct for record_drop::Drain {\n    fn drop_glue",
            "consumes Option<Box<u32>>(self.slot);",
            "owns Option<Box<u32>>(self.slot);",
            "missing resource fact",
        ),
    ] {
        let start = RECORDS.find(head).unwrap();
        let mut invalid = RECORDS[..start].to_owned();
        invalid.push_str(&RECORDS[start..].replacen(clause, replacement, 1));
        refused(&invalid, head, expected);
    }

    // Expansion can replace a proof's use of a member with its
    // definition. Dropping a guard from the contract is still an edit.
    let (session, _) = ProgramVerificationSession::new_program_prepared(RECORDS, &prepared)
        .unwrap_or_else(|error| panic!("{}", error.report()));
    let weakened = RECORDS.replacen(
        "requires Destruct::ready<record_drop::Payload<T>>(self.contents);",
        "requires true;",
        1,
    );
    let (line, column) = claims::position(&weakened, "requires true;\n    } ‸by {");
    let error = session
        .verify_at_prepared(&weakened, line, column)
        .err()
        .expect("a proof rewrite cannot remove its contract's guard");
    assert!(
        error
            .report()
            .contains("changed source outside the selected proof unit"),
        "{}",
        error.report()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: saved enum field round-trip audit"]
fn saved_record_field_guards_round_trip() {
    let records = check_rust_round_trip("design/charon-trial/record-drop", "records.click");
    assert!(
        records.lines().any(|line| {
            let raised = line.split('\t').nth(7).unwrap();
            raised.contains("match at(") && raised.contains("_batch.contents)")
        }),
        "expected a match on the caller's saved payload field"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: record destructor certificates"]
fn record_drop_proofs_expand_and_replay() {
    let prepared = replay_rust_functions(
        "record-drop",
        RECORDS,
        &[
            "queue", "finish", "discard", "concrete", "boxed", "archive", "inline", "guard",
        ],
    );
    // Only the written proof of Batch requests the standalone vector
    // predicate. Its whole expansion must replay in the original session.
    for site in [
        "requires Destruct::ready<record_drop::Payload<T>>(self.contents);\n    } ‸by {",
        "consumes Option<Box<u32>>(self.slot);\n    } ‸by {",
        "requires Destruct::ready<record_drop::Cleanup<T>>(self.first);\n    } ‸by {",
    ] {
        verify_and_replay_rust_contract(RECORDS, &prepared, site);
    }
}
