use super::*;

#[cfg(not(feature = "fast-gate"))]
const RECORDS: &str = include_str!("../../design/charon-trial/owned-drop/records.click");

#[test]
fn both_products_in_an_active_variant_use_their_record_operation() {
    use click::languages::rust::{
        names::display_rust_names,
        schema::{MirTerminator, ValueDrop},
    };

    let p = Project::from_fixture("design/charon-trial/owned-drop");
    let prepared = p.prepared_as("records.rs");
    let body = prepared
        .export()
        .functions
        .iter()
        .find(|f| display_rust_names(&f.name) == "owned_drop::run")
        .unwrap()
        .mir
        .as_ref()
        .unwrap();
    let variants = body
        .blocks
        .iter()
        .find_map(|block| match &block.terminator {
            MirTerminator::DropValue {
                action: ValueDrop::Enum { variants, .. },
                ..
            } => Some(variants),
            _ => None,
        })
        .unwrap();
    let (_, pair) = variants.iter().find(|(name, _)| name == "Pair").unwrap();
    assert_eq!(pair.len(), 2);
    for action in pair {
        assert!(matches!(action, ValueDrop::Destructor { record }
            if display_rust_names(record) == "owned_drop::Drain"));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: raise-lower audit of saved product owners"]
fn saved_resources_keep_their_nested_pattern_bindings() {
    let records = check_rust_round_trip("design/charon-trial/owned-drop", "records.click");
    assert!(
        records.lines().any(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            fields[2] == "ResourceContains"
                && fields[7].contains("at(")
                && fields[7].contains("match ")
                && fields[7].contains("::Drain(")
        }),
        "expected a saved match projecting the option from a moved record"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: consuming record certificates"]
fn owned_record_proofs_expand_and_replay() {
    replay_rust_functions(
        "owned-drop",
        RECORDS,
        &[
            "finish",
            "run",
            "release",
            "optional_ticket",
            "relay",
            "exchange",
            "close",
            "clear",
            "build",
            "boxed_ticket",
            "ticket_slots",
            "batches",
            "boxed_batches",
            "nested_boxes",
            "choose",
        ],
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: consuming record contract mutations"]
fn a_move_supplies_only_its_storage_and_field_owners() {
    let p = Project::from_fixture("design/charon-trial/owned-drop");
    let prepared = p.prepared_as("records.rs");
    let refuse = |head: &str, clause: &str, replacement: &str, expected: &[&str]| {
        assert_eq!(RECORDS.matches(clause).count(), 1);
        let invalid = RECORDS.replace(clause, replacement);
        let error = verify_rust_proof_after(&invalid, &prepared, head)
            .expect_err("the missing permission or guard must matter");
        let report = error.report();
        let report = click::languages::rust::names::display_rust_names(&report);
        for message in expected {
            assert!(
                report.contains(message),
                "{head}: expected {message}: {report}"
            );
        }
    };
    // The direct and embedded uses select one checked contract. The
    // declaration order of Batch is independent of its memory layout.
    refuse(
        "fn owned_drop::close",
        "requires batch.state == 0u32;",
        "",
        &["parameter(x).state == 0u32"],
    );
    refuse(
        "fn owned_drop::clear",
        "requires Destruct::ready<Vec<Option<owned_drop::Batch<U>>>>(rows);",
        "",
        &[
            "vec::get(rows",
            "Option::Some",
            "== 0u32",
            "Destruct::ready<U>",
        ],
    );
    refuse(
        "fn owned_drop::release",
        "requires state == 0u32;",
        "",
        &["parameter(x).state == 0u32"],
    );
    refuse(
        "fn owned_drop::release",
        "requires other == 0u32;",
        "",
        &["other == 0"],
    );
    refuse(
        "fn owned_drop::boxed_ticket",
        "requires ticket.state == 0u32;",
        "",
        &["ticket.state == 0u32"],
    );
    refuse(
        "fn owned_drop::optional_ticket",
        "Destruct::ready<owned_drop::Ticket>(ticket)",
        "true",
        &["Option::Some", "== 0u32"],
    );
    refuse(
        "fn owned_drop::ticket_slots",
        "requires Destruct::ready<Vec<Option<Box<owned_drop::Ticket>>>>(tickets);",
        "",
        &["vec::get(tickets", "Option::Some", ".state == 0u32"],
    );
    refuse(
        "fn owned_drop::batches",
        "Destruct::ready<owned_drop::Batch<T>>(click::rust::vec::get(rows, i))",
        "true",
        &["vec::get(rows", "== 0u32", "Destruct::ready<T>"],
    );
    refuse(
        "fn owned_drop::boxed_batches",
        "requires Destruct::ready<Vec<Box<owned_drop::Batch<T>>>>(rows);",
        "",
        &["vec::get(rows", "== 0u32", "Destruct::ready<T>"],
    );
    refuse(
        "fn owned_drop::nested_boxes",
        "requires Destruct::ready<Vec<Box<Box<T>>>>(items);",
        "",
        &["Destruct::ready<T>", "vec::get(items"],
    );
    // A stronger contract would break these callers, which only move.
    refuse(
        "fn owned_drop::relay",
        "ensures result == x;",
        "requires Destruct::ready<T>(x); ensures result == x;",
        &["parameter(x).state == 0u32"],
    );
    refuse(
        "fn owned_drop::exchange",
        "owns *left;",
        "owns *left; requires Destruct::ready<T>(*left);",
        &["vec::get(*a", "== 0u32", "Destruct::ready<A>"],
    );
    refuse(
        "fn owned_drop::choose",
        "ensures result == (if second { b } else { a });",
        "ensures result == a;",
        &["ensures result == a", "second"],
    );
    refuse(
        "fn owned_drop::finish",
        "consumes owned_drop::Drain(d);",
        "owns owned_drop::Drain(d);",
        &["missing resource fact", "Option<Box<u32>>"],
    );
    for (replacement, message) in [
        ("fn drop_glue(self) { owns *self; }", "extra memory"),
        (
            "fn drop_glue(self) { requires self != 0; }",
            "storage address",
        ),
        (
            "fn drop_glue(&mut self) { owns *self; consumes Option<Box<u32>>(self.slot); }",
            "explicit memory contract",
        ),
    ] {
        refuse(
            "fn owned_drop::finish",
            "fn drop_glue(self) {}",
            replacement,
            &[message],
        );
    }
    // The implementation of each consuming contract is still checked.
    refuse(
        "impl Destruct for owned_drop::Drain {\n    fn drop_glue",
        "ensures self.slot == Option<Box<u32>>::None;",
        "",
        &["could not establish", "self.slot"],
    );
    refuse(
        "impl<T> Destruct for owned_drop::Batch<T> {\n    fn drop_glue",
        "requires Destruct::ready<Vec<T>>(self.contents);",
        "",
        &["Vec::drop<T>", "Destruct::ready<T>"],
    );
}
