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
            let instances = RESOURCE_SCALAR_INSTANTIATIONS.get();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                validate_click_definitions(&file)
            });
            result.unwrap();
            assert_eq!(resource_fact_checks() - before, count);
            // The final read has no successor. Its own authority check
            // uses empty memory, and no materialized copy is needed.
            assert_eq!(
                RESOURCE_SCALAR_INSTANTIATIONS.get() - instances,
                if value == "x" { 0 } else { 2 * count - 1 },
            );
            assert!(work > 0);
            costs.push(work);
        }
        for pair in costs.windows(2) {
            assert!(pair[1] <= 3 * pair[0], "{value} fact costs: {costs:?}");
        }
    }
}

#[test]
fn a_clause_base_is_checked_against_the_clause_that_holds_its_pointer() {
    let _session = crate::kernel::VerificationSession::enter();
    // One clause holds every pointer, or each pointer has a clause of its own.
    for shared in [true, false] {
        let mut costs = Vec::new();
        for count in [16, 32, 64] {
            let rows = (0..count).map(|i| format!("owns q[{i}][0..1];\n"));
            let pointers = if shared {
                format!("owns q[0..{count}];")
            } else {
                (0..count).map(|i| format!("owns q[{i}];\n")).collect()
            };
            let source = format!(
                "resource rows(q: int32**) {{ {}{pointers} }}",
                rows.collect::<String>()
            );
            let file = parser::parse(&source).unwrap();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                validate_click_definitions(&file)
            });
            result.unwrap();
            assert!(work > 0);
            costs.push(work);
        }
        for pair in costs.windows(2) {
            assert!(pair[1] <= 3 * pair[0], "shared {shared}: {costs:?}");
        }
    }
}

#[test]
fn predicate_cycle_check_reads_each_body_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for count in [64, 128, 256] {
        // Every predicate applies its two predecessors, so a search that
        // followed calls again from each caller would double per level.
        let mut source =
            "predicate p0(x: int32) { x == 0 }\npredicate p1(x: int32) { p0(x) }\n".to_string();
        for i in 2..count {
            source += &format!(
                "predicate p{i}(x: int32) {{ p{}(x) and p{}(x) }}\n",
                i - 1,
                i - 2
            );
        }
        let file = parser::parse(&source).unwrap();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            reject_predicate_cycles(file.predicate_definitions().iter(), &file.bounds)
        });
        result.unwrap();
        assert!(work > 0);
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(pair[1] <= 3 * pair[0], "predicate cycle costs: {costs:?}");
    }
}

#[test]
fn entry_reads_of_a_contract_that_can_lock_are_checked_once_each() {
    let mut costs = Vec::new();
    // The first run also pays for what every later one reuses.
    for size in [8, 8, 16, 32] {
        // Every cell is owned and read under a guard, beside unrelated
        // resources, half of which hold the right themselves.
        let resources = (0..size)
            .map(|i| match i % 2 {
                0 => format!("resource r{i}(m: void*) {{ owns mutex_use(m); }}\n"),
                _ => format!("resource r{i}(m: void*) {{ owns r{}(m); }}\n", i - 1),
            })
            .collect::<String>();
        let cells = (0..size)
            .map(|i| {
                let next = i + 1;
                format!(
                    "owns p[{i}..{next}]; requires n == {i} implies p[{i}] == n;
                     ensures p[{i}] == old(p[{i}]);\n"
                )
            })
            .collect::<String>();
        let work = |right: &str| {
            let click = format!(
                "target \"x86_64-unknown-linux-gnu\"; runtime \"modeled-pthread\";
                 verifying \"m.c\"; {resources}
                 void f(pthread_mutex_t *m, int *p, int n) {{ {right} {cells} }}"
            );
            let c = "#include <pthread.h>\nvoid f(pthread_mutex_t *m, int *p, int n) {}";
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                verify_c_sources(&click, &[("m.c", c)])
            });
            result.unwrap();
            work
        };
        // The check is what the right adds.
        costs.push(work("owns mutex_use(m);") - work(""));
    }
    for pair in costs[1..].windows(2) {
        assert!(
            pair[0] > 0 && pair[0] < pair[1] && 2 * pair[1] <= 5 * pair[0],
            "{costs:?}"
        );
    }
}

#[test]
fn entry_reads_bounded_by_a_rearranged_comparison_cost_one_lookup_each() {
    let mut costs = Vec::new();
    // The first run also pays for what every later one reuses.
    for size in [8, 8, 16, 32] {
        // Every bound is a guard with its terms moved, beside ever more
        // comparisons of the same name.
        let stated = (0..size)
            .map(|i| {
                format!(
                    "requires n < 1000 + {i};
                     requires forall (k: int32) {{
                         0 <= k and k < n - 1 implies p[k + 1] != {i}
                     }};\n"
                )
            })
            .collect::<String>();
        let work = |right: &str| {
            let click = format!(
                "target \"x86_64-unknown-linux-gnu\"; runtime \"modeled-pthread\";
                 verifying \"m.c\";
                 void f(pthread_mutex_t *m, int *p, int n) {{
                     {right} requires 0 <= n; owns p[0..n]; {stated}
                 }}"
            );
            let c = "#include <pthread.h>\nvoid f(pthread_mutex_t *m, int *p, int n) {}";
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                verify_c_sources(&click, &[("m.c", c)])
            });
            result.unwrap();
            work
        };
        costs.push(work("owns mutex_use(m);") - work(""));
    }
    for pair in costs[1..].windows(2) {
        assert!(
            pair[0] > 0 && pair[0] < pair[1] && 2 * pair[1] <= 5 * pair[0],
            "{costs:?}"
        );
    }
}
