use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/enumerate/enumerate.click");

fn prepared_enumeration() -> click::languages::rust::PreparedRustImport {
    let p = Project::from_fixture("design/charon-trial/enumerate");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p.prepared().unwrap()
}

/// `slice.iter().enumerate()` is `core`'s `Enumerate { iter, count }`: the
/// index each iteration yields is `iter.count`, and the element is the one
/// at `iter.as_slice()`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.9s in the parallel gate"]
fn charon_enumerated_slice_loops_verify_from_their_count() {
    ProgramVerificationSession::new_program_prepared(SIDECAR, prepared_enumeration())
        .unwrap_or_else(|error| panic!("{error:?}"));
}

fn rejects_enumeration_mutation(before: &str, after: &str, function: &str) {
    assert!(SIDECAR.contains(before), "{before}");
    let invalid = SIDECAR.replacen(before, after, 1);
    // The positive test checks the complete fixture. Each mutation checks
    // only its changed function, retaining the other contracts as interfaces.
    let error = verify_rust_function(&invalid, &prepared_enumeration(), function)
        .err()
        .unwrap_or_else(|| panic!("`{before}` -> `{after}` must fail"));
    assert_eq!(error.kind(), click::surface::ClickErrorKind::Proof);
    let rendered = format!("{error:?} {error}");
    assert!(rendered.contains(function), "{function}: {rendered}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 9.5s in the parallel gate"]
fn charon_enumeration_rejects_shifted_yielded_index() {
    // The index yielded is the count before the element is counted.
    rejects_enumeration_mutation(
        "        invariant iter.count != 0u64 implies last == iter.count - 1u64;\n",
        "        invariant iter.count != 0u64 implies last == iter.count;\n",
        "last_index",
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: additional enumerate invariant and element-bound mutations"]
fn charon_enumeration_rejects_an_advance_before_the_first_pass() {
    // The enumerated iterator starts with every element left.
    rejects_enumeration_mutation(
        "        invariant iter.len() <= bytes.len();\n",
        "        invariant iter.len() < bytes.len();\n",
        "last_index",
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: additional enumerate invariant and element-bound mutations"]
fn charon_enumeration_rejects_understated_element_bound() {
    // A `u16` element can be 65535.
    rejects_enumeration_mutation(
        "    ensures result <= 65535u32;\n",
        "    ensures result <= 65534u32;\n",
        "last_pair",
    );
}

/// An enumerated loop's `next` binds the index and the element itself: the
/// `Option` MIR returns, its tag test and its temporary are gone.
#[test]
fn charon_enumerated_loops_bind_their_index_and_element_without_an_option() {
    use click::languages::rust::schema::{MirStatement, Type};
    let prepared = prepared_enumeration();
    let mut bound = 0;
    let mut bound_copied_byte = false;
    for function in &prepared.export().functions {
        let Some(mir) = &function.mir else { continue };
        // `for entry in ...` keeps the pair, which the next test reads.
        if function.name == "last_entry" {
            continue;
        }
        assert!(
            !mir.locals
                .iter()
                .any(|local| matches!(local.value_type, Type::EnumerateOption { .. })),
            "{}",
            function.name
        );
        for statement in mir.blocks.iter().flat_map(|block| &block.statements) {
            if let MirStatement::EnumerateNext {
                option,
                index,
                element,
                taken,
                ..
            } = statement
            {
                assert_eq!(option, &None, "{}: {statement:?}", function.name);
                assert!(
                    (index.is_none() && element.is_none()) || *taken == Some(true),
                    "{}: {statement:?}",
                    function.name
                );
                bound += usize::from(index.is_some() || element.is_some());
                bound_copied_byte |= function.name == "last_index"
                    && index.as_ref().is_some_and(|name| name == "i")
                    && element.as_ref().is_some_and(|name| name == "_byte");
            }
        }
    }
    assert!(bound > 0);
    assert!(bound_copied_byte);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: expand and replay an enumerated slice proof"]
fn charon_enumerated_slice_count_expands_and_replays() {
    let prepared = prepared_enumeration();
    let claim = &claims::claim_prepared(
        SIDECAR,
        &prepared,
        "ensures bytes.len() != 0u64 implies result == bytes.len() - 1u64;\n} ‸by {",
    );
    let expanded =
        click::surface::expand_program_prepared_claim_source_by_label(SIDECAR, &prepared, claim)
            .unwrap();
    assert_ne!(expanded, SIDECAR);
    assert!(!expanded.contains("<enumeration count>"), "{expanded}");
    assert!(!expanded.contains("_count"), "{expanded}");
    click::surface::without_implicit_solve_for_claim(claim, || {
        ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
            .map(|_| ())
            .map_err(|error| error.to_string())
    })
    .unwrap();
}

/// A pattern that keeps the pair, `for entry in xs.iter().enumerate()`,
/// binds the tuple `(usize, &T)` the `Option` holds, and `*entry.1` reads
/// its element (`design/tuples.md`, step T2).
#[test]
fn charon_enumerated_pair_is_a_tuple_value() {
    use click::languages::rust::schema::{Expression, MirStatement, Type};
    let prepared = prepared_enumeration();
    let function = prepared
        .export()
        .functions
        .iter()
        .find(|function| function.name == "last_entry")
        .unwrap();
    let mir = function.mir.as_ref().unwrap();
    let entry = mir
        .locals
        .iter()
        .find(|local| local.name == *"entry")
        .unwrap();
    assert_eq!(
        entry.value_type,
        Type::Tuple {
            components: vec![
                Type::Usize,
                Type::Reference {
                    mutable: false,
                    pointee: Box::new(Type::U16),
                },
            ],
        }
    );
    assert!(
        mir.blocks.iter().flat_map(|block| &block.statements).any(
            |statement| matches!(statement, MirStatement::Assign {
                target: Expression::Local { name },
                value: Expression::SharedArrayOptionElement { .. },
            } if *name == entry.name)
        ),
        "{mir:?}"
    );
    // The loop's facts name the iterator's remaining slice where the
    // iteration entered, so each elaborates with no `Untyped` part.
    let (outcome, untyped) = click::instrumentation::collect_untyped_clauses(|| {
        verify_rust_function(SIDECAR, &prepared, "last_entry")
    });
    outcome.unwrap_or_else(|error| panic!("{error:?}"));
    assert!(untyped.is_empty(), "{untyped:#?}");
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: enumerate tuple pair element-bound mutation"]
fn charon_enumerated_pair_rejects_understated_element_bound() {
    // `*entry.1` reads a `u16`, which can be 65535.
    rejects_enumeration_mutation(
        "fn last_entry(words: &[u16]) -> u32 {\n    views words[0..words.len()];\n    ensures result <= 65535u32;\n",
        "fn last_entry(words: &[u16]) -> u32 {\n    views words[0..words.len()];\n    ensures result <= 65534u32;\n",
        "last_entry",
    );
}
