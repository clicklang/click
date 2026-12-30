use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/assignment-order/order.click");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: six invalid applications, 1.15s with predicate selection"]
fn a_selected_predicate_checks_its_receiver_even_without_preconditions() {
    let p = Project::from_fixture("design/charon-trial/assignment-order");
    let source = SIDECAR.replacen(
        "    ensures result == a;",
        "    requires Destruct::ready<bool>(Destruct::ready<u32>(a));\n    ensures result == a;",
        1,
    );
    assert_ne!(source, SIDECAR);
    fs::write(p.root.join("borrow.click"), &source).unwrap();
    let prepared = p.prepared().unwrap();
    verify_rust_function(&source, &prepared, "swap").unwrap();
    // A scalar's consuming operation has no value premises. Its typed
    // argument still has to match, including under a quantifier.
    for guard in [
        "Destruct::ready<u32>(false)",
        "forall (i: u32) { Destruct::ready<bool>(i) }",
        "Destruct::ready<u32>(missing(a))",
        "Destruct::ready<u32>(unknown + 1u32)",
        "Destruct::ready<u32>()",
        "Destruct::ready<u32>(a, b)",
    ] {
        let invalid = source.replace(
            "requires Destruct::ready<bool>(Destruct::ready<u32>(a));",
            &format!("requires {guard};"),
        );
        let error = verify_rust_function(&invalid, &prepared, "swap").unwrap_err();
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Type,
            "{error}"
        );
        assert!(error.report().contains("Destruct::ready"), "{error}");
    }
}

#[test]
fn a_rust_predicate_instance_can_select_another_functions_preconditions() {
    let p = Project::from_fixture("design/charon-trial/assignment-order");
    let source = SIDECAR.replacen(
        "fn swap(a: u32, b: u32) -> u32 {\n    ensures result == a;\n}",
        "bound Release<T> { predicate ready(value: T); }
         instance Release<uint32> { predicate ready = requires(take_then_test); }

         theorem logical<X: Destruct>(x: X) {
             requires Destruct::ready(x);
             ensures Destruct::ready<X>(x);
         }

         fn swap(a: u32, b: u32) -> u32 {
             requires Release::ready(a);
             ensures result == 7u32;
         } by {
             reveal(Release::ready(a));
             have a == 7u32;
             step_until(function.exit);
         }",
        1,
    );
    assert_ne!(source, SIDECAR);
    fs::write(p.root.join("borrow.click"), &source).unwrap();
    let prepared = p.prepared().unwrap();
    verify_rust_function(&source, &prepared, "swap").unwrap();
    // Only Rust program type parameters have implicit evidence. Click
    // binders in the same sidecar still use ordinary bound inference.
    verify_rust_proof_after(&source, &prepared, "theorem logical<").unwrap();
    let unbounded = source.replace("logical<X: Destruct>", "logical<X>");
    let error = verify_rust_proof_after(&unbounded, &prepared, "theorem logical<").unwrap_err();
    assert!(error.report().contains("X: Destruct"), "{error}");
    // Leave the body, postcondition and proof unchanged. Only the selected
    // requirement was evidence for the claim about `a`.
    let changed = source.replace("requires n == 7u32;", "requires n == 6u32;");
    assert_ne!(changed, source);
    let error = verify_rust_function(&changed, &prepared, "swap").unwrap_err();
    assert_eq!(
        error.kind(),
        click::surface::ClickErrorKind::Proof,
        "{error}"
    );
}

/// A struct assignment reads every operand before it writes a field, directly
/// or through a borrow of the struct, and a loop left by `break` tests its
/// guard after the header's assignments. Each changed claim is what running
/// them in the wrong order would give.
#[test]
fn charon_assignments_read_their_operands_before_they_write() {
    let p = Project::from_fixture("design/charon-trial/assignment-order");
    fs::write(p.root.join("borrow.click"), SIDECAR).unwrap();
    let prepared = p.prepared().unwrap();
    ProgramVerificationSession::new_program_prepared(SIDECAR, &prepared)
        .unwrap_or_else(|error| panic!("{error:?}"));
    // Invariants that hold if the guard reads `held` after it is cleared.
    let stale = SIDECAR.replacen(
        "        invariant i == 0u32;\n        invariant held == 7u32;\n",
        "        invariant i <= 1u32;\n        invariant i == 0u32 implies held == 7u32;\n        invariant i == 1u32 implies held == 0u32;\n",
        1,
    );
    assert_ne!(stale, SIDECAR);
    for (sidecar, function, before, after) in [
        (SIDECAR, "swap", "result == a;", "result == b;"),
        (
            SIDECAR,
            "swap_through_a_borrow",
            "result == a;",
            "result == b;",
        ),
        (
            &stale,
            "take_then_test",
            "result == 7u32;",
            "result == 0u32;",
        ),
    ] {
        let (rest, contract) = sidecar.split_once(&format!("fn {function}(")).unwrap();
        let changed = contract.replacen(before, after, 1);
        assert_ne!(contract, changed, "{function}");
        let invalid = format!("{rest}fn {function}({changed}");
        let error = verify_rust_function(&invalid, &prepared, function)
            .err()
            .unwrap_or_else(|| panic!("{function}: false claim must fail"));
        assert_eq!(
            error.kind(),
            click::surface::ClickErrorKind::Proof,
            "{function}: {error}"
        );
    }
}
