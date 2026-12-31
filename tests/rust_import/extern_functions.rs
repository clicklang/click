use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/extern-functions/ffi.click");

const INTERFACE: &str =
    include_str!("../../design/charon-trial/extern-functions/ffi.interface.click");

fn extern_function_project() -> Project {
    let p = Project::from_fixture("design/charon-trial/extern-functions");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    p
}

// `caller` calls `clamp_reading`, declared in an `unsafe extern "C"` block,
// under the imported interface contract: it must establish the
// precondition, may use only the postcondition, and the head must restate
// the declaration.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn charon_extern_block_calls_meet_their_extern_contract() {
    let p = extern_function_project();
    let prepared = p.prepared().unwrap();
    let verify = |sidecar: &str, interface: &str| {
        let path = p.root.join("borrow.click");
        fs::write(p.root.join("ffi.interface.click"), interface).unwrap();
        let project = click::cli::read_click_project(&path, sidecar).unwrap();
        click::surface::verify_program_prepared_project(&project, &prepared)
    };
    verify(SIDECAR, INTERFACE).unwrap_or_else(|error| panic!("{error:?}"));

    // The imported Rust declaration is positional. The interface supplies
    // names for its contract, with the exact declared parameter types.
    let renamed = INTERFACE.replace("raw", "value");
    verify(SIDECAR, &renamed).unwrap_or_else(|error| panic!("{error:?}"));
    for (before, after, expected) in [
        ("    requires raw >= 0;\n", "", "precondition clause 1 of"),
        ("result <= 101;", "result <= 100;", "unclosed goal"),
    ] {
        let invalid = SIDECAR.replace(before, after);
        assert_ne!(invalid, SIDECAR);
        let error = verify(&invalid, INTERFACE).expect_err("the caller must satisfy its contract");
        assert!(format!("{error:?}").contains(expected), "{error:?}");
    }

    let invalid_interface = INTERFACE.replace("raw: i32", "raw: u32");
    let error = verify(SIDECAR, &invalid_interface)
        .expect_err("the interface must match the Rust declaration");
    assert!(
        format!("{error:?}")
            .contains("parameter 1 in `ffi.rs`: .click has `unsigned int raw`, C has `int raw`"),
        "{error:?}"
    );

    let invalid = SIDECAR.replace("import \"ffi.interface.click\";", INTERFACE);
    let error = verify(&invalid, INTERFACE).expect_err("the Rust declaration has no body");
    assert!(
        format!("{error:?}").contains("is declared in an `extern` block and has no body to verify"),
        "{error:?}"
    );
}

#[cfg(not(feature = "fast-gate"))]
#[test]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn charon_extern_function_tools_recheck_expanded_certificates() {
    let p = extern_function_project();
    for command in ["verify", "profile", "audit expansion"] {
        assert_cli(&p, &command.split(' ').collect::<Vec<_>>());
    }
    assert_cli(
        &p,
        &[
            "expand",
            "--claim",
            &p.claim("ensures 1 <= result and result <= 101;"),
            "--in-place",
        ],
    );
    assert_cli(&p, &["verify"]);
}

// Click trusts an `extern fn`, so a contract silent about an owning value the
// call takes would leave the caller owning what it moved. Each such value
// needs a `consumes` clause: a box, a value behind a type parameter, and a struct's box,
// which only a clause at its field states.
#[test]
fn charon_an_extern_contract_states_what_happens_to_each_owned_argument() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/extern-owned-arguments");
    let sidecar = fs::read_to_string(p.root.join("handover.click")).unwrap();
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let prepared = p.prepared().unwrap();
    let verify = |sidecar: &str| {
        ProgramVerificationSession::new_program_prepared(sidecar, &prepared)
            .map(|_| ())
            .map_err(|error| format!("{error:?} {error}"))
    };
    verify(&sidecar).unwrap_or_else(|error| panic!("{error}"));
    let slot = "    consumes Box<u64>(slot.item);\n}\n\n// A";
    for (clause, silent, parameter, suggestion) in [
        ("    consumes Box<u64>(b);\n}", "}", "b", "Box<u64>(b)"),
        // Lending the box, or taking it only sometimes, leaves it with the
        // caller.
        (
            "    consumes Box<u64>(b);\n}",
            "    views Box<u64>(b);\n}",
            "b",
            "Box<u64>(b)",
        ),
        (
            "    consumes Box<u64>(b);\n}",
            "    if *b == 3u64 { consumes Box<u64>(b); }\n}",
            "b",
            "Box<u64>(b)",
        ),
        ("    consumes T(x);\n", "", "x", "T(x)"),
        (slot, "}\n\n// A", "slot", "Box<u64>(slot.item)"),
        (
            slot,
            "    consumes handover::Slot(slot);\n}\n\n// A",
            "slot",
            "Box<u64>(slot.item)",
        ),
    ] {
        assert!(sidecar.contains(clause), "{clause}");
        let error = verify(&sidecar.replacen(clause, silent, 1)).unwrap_err();
        for expected in [
            format!("this `extern fn` takes `{parameter}` by value"),
            format!("such as `consumes {suggestion};`"),
        ] {
            assert!(error.contains(&expected), "{error}");
        }
    }
    // With the clauses written, the caller cannot keep what it moved.
    for owner in ["Box<u64>(b)", "Vec<u32>(v)", "Box<u64>(slot.item)"] {
        let (externs, caller) = sidecar.split_once("fn handover::hand_over").unwrap();
        let kept = caller.replace(&format!("consumes {owner}"), &format!("owns {owner}"));
        assert_ne!(kept, caller);
        verify(&format!("{externs}fn handover::hand_over{kept}")).unwrap_err();
    }
}

// At a struct whose destructor has its own contract, `consumes T(x);` states
// nothing, so a trusted generic function would leave the caller owning the
// box it moved.
#[test]
fn charon_a_generic_extern_contract_does_not_take_a_struct_with_a_destructor() {
    let p = Project::from_fixture("tests/fixtures/rust-verification/extern-generic-destructor");
    let sidecar = fs::read_to_string(p.root.join("keep.click")).unwrap();
    fs::write(p.root.join("borrow.click"), &sidecar).unwrap();
    let error = ProgramVerificationSession::new_program_prepared(&sidecar, p.prepared().unwrap())
        .map(|_| ())
        .map_err(|error| format!("{error:?} {error}"))
        .unwrap_err();
    assert!(
        error.contains("this generic `extern fn` takes `x` by value"),
        "{error}"
    );
}
