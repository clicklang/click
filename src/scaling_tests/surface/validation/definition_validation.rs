// Scaling tests of src/surface/validation/definition_validation.rs.
use super::*;

#[test]
fn resource_fact_authority_extends_the_checked_prefix_once() {
    let _session = crate::kernel::VerificationSession::enter();
    for value in ["x", "p[0]"] {
        let mut costs = Vec::new();
        for count in [16, 32, 64] {
            let facts = (0..count)
                .map(|i| format!("fact {value} != {i};\n"))
                .collect::<String>();
            let source =
                format!("resource bounded(p: int32*, x: int32) {{ views p[0..1]; {facts} }}");
            // Parse before measuring so first use of the library cannot
            // hide a repeated walk over the earlier facts.
            let file = parser::parse(&source).unwrap();
            let before = resource_fact_checks();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                validate_click_definitions(&file)
            });
            result.unwrap();
            assert_eq!(resource_fact_checks() - before, count);
            assert!(work > 0);
            costs.push(work);
        }
        for pair in costs.windows(2) {
            assert!(pair[1] <= 3 * pair[0], "{value} fact costs: {costs:?}");
        }
    }
}
