// Scaling tests of src/surface/validation/function_memory.rs.
use super::*;
use crate::surface::{PredicateEnvironment, parser};

#[test]
fn whole_state_predicates_are_found_in_a_bounded_number_of_body_reads() {
    let _session = crate::kernel::VerificationSession::enter();
    let functions = ClickFunctionEnvironment::new(&[]);
    for (base, beyond) in [("p[0][0] == 7", true), ("p[0] == p[0]", false)] {
        let mut costs = Vec::new();
        for count in [64, 128, 256] {
            // Every predicate applies its two predecessors, so a search that
            // read a body again for each caller of a caller would double per
            // level.
            let mut source = format!(
                "predicate p0(p: int32**) {{ {base} }}\npredicate p1(p: int32**) {{ p0(p) }}\n"
            );
            for i in 2..count {
                source += &format!(
                    "predicate p{i}(p: int32**) {{ p{}(p) and p{}(p) }}\n",
                    i - 1,
                    i - 2
                );
            }
            let file = parser::parse(&source).unwrap();
            let environment = PredicateEnvironment::new(file.predicate_definitions());
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                predicates_reading_whole_state(&environment.definitions, &functions)
            });
            assert_eq!(found.len(), if beyond { count } else { 0 });
            assert!(work >= count && work <= 3 * count, "{base}: {work}");
            costs.push(work);
        }
        for pair in costs.windows(2) {
            assert!(pair[1] <= 3 * pair[0], "{base} costs: {costs:?}");
        }
    }
}
