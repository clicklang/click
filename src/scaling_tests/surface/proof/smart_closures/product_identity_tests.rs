// Scaling coverage for the product identity `close()` plans
// (`prove_operation_identities`, `prove_product_bound_from_ranges`).

/// The smart `close()` work for one theorem per size, in one source, so the
/// library is set up once. `theorem` writes the theorem for a size from its
/// unrelated parameters and facts.
fn close_work(sizes: &[usize], theorem: impl Fn(usize, &str, &str) -> String) -> Vec<usize> {
    let source = sizes
        .iter()
        .map(|size| {
            let parameters = (0..*size)
                .map(|index| format!(", u{index}: uint16"))
                .collect::<String>();
            let unrelated = (0..*size)
                .map(|index| format!("    requires to_integer(u{index}) <= {index};\n"))
                .collect::<String>();
            theorem(*size, &parameters, &unrelated)
        })
        .collect::<String>();
    let (result, work) = crate::instrumentation::collect_tactic_work(|| {
        crate::surface::verify_click_theorems(&source)
    });
    result.unwrap();
    let samples = work
        .iter()
        .filter(|sample| sample.tactic.tactic_name == "close" && sample.tactic.class == "smart")
        .map(|sample| sample.work)
        .collect::<Vec<_>>();
    assert_eq!(samples.len(), sizes.len(), "{samples:?}");
    samples
}

/// The product's lower bound comes from its operands' type ranges and its
/// identity from the two bounds, so the `close()` that plans them does no more
/// work as unrelated parameters and facts grow.
#[test]
fn product_identity_planning_ignores_unrelated_facts() {
    let sizes = [0usize, 8, 32];
    let samples = close_work(&sizes, |size, parameters, unrelated| {
        format!(
            "theorem product_identity_{size}(a: uint16, b: uint16{parameters}) {{
{unrelated}    requires to_integer(a) * to_integer(b) <= 65535;
    let r: uint16 = a * b;
    ensures to_integer(r) == to_integer(a) * to_integer(b) by {{
        have to_integer(r) == to_integer(a) * to_integer(b) by close();
        close();
    }}
}}
"
        )
    });
    let baseline = samples[0];
    assert!(
        samples.iter().all(|work| *work <= baseline + 64),
        "unrelated facts grew the product identity's planning at sizes {sizes:?}: {samples:?}"
    );
}

/// An operand a fact defines reaches the identity through an equality
/// rewrite. The search rejects an unprovable rewritten equality by asking
/// the ambient context, and that query reads no fact unconnected to the
/// goal, so unrelated facts do not grow the `close()`.
#[test]
fn defined_operand_product_identity_ignores_unrelated_facts() {
    let sizes = [0usize, 8, 32];
    let samples = close_work(&sizes, |size, parameters, unrelated| {
        format!(
            "theorem defined_product_{size}(a: uint16, b: uint16, r: uint16{parameters}) {{
{unrelated}    requires to_integer(a) * to_integer(b) <= 65535;
    requires r == (let p: uint16 = a * b; p);
    ensures to_integer(r) == to_integer(a) * to_integer(b) by {{
        have to_integer(r) == to_integer(a) * to_integer(b) by close();
        close();
    }}
}}
"
        )
    });
    let baseline = samples[0];
    assert!(
        samples.iter().all(|work| *work <= baseline + 64),
        "unrelated facts grew the defined operand's identity at sizes {sizes:?}: {samples:?}"
    );
}
