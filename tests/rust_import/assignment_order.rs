use super::*;

const SIDECAR: &str = include_str!("../../design/charon-trial/assignment-order/order.click");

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
