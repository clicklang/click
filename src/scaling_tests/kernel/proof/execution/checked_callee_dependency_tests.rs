// Scaling tests of `src/kernel/proof/execution.rs` (module `checked_callee_dependency_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// Reusing a wide summary must visit its syntax once, rather than once
/// per occurrence. Both the call count and reuse count grow here.
#[test]
fn checked_callee_summary_reuse_scales_with_input_not_product() {
    let mut previous = None;
    for size in [16, 64, 256, 1024] {
        let mut body = ProgramStatement::Skip;
        for index in 0..size {
            body = ProgramStatement::seq(
                Arc::new(body),
                Arc::new(crate::kernel::program_call(
                    format!("callee_{index}"),
                    vec![],
                )),
            );
        }
        let summary = crate::kernel::program_while(
            crate::kernel::program_expression::int32_literal(1),
            vec![],
            body,
        );
        let events = (0..size)
            .map(|_| {
                CheckedExecutionEvent::Statement(Theorem::new(
                    Proposition::ProgramStatementVerifies {
                        state: Box::new(ExecutionState::new()),
                        statement: Box::new(summary.clone()),
                        outcome: StatementOutcome::Normal(Box::new(ExecutionState::new())),
                    },
                ))
            })
            .collect::<Vec<_>>();
        let (calls, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut calls = std::collections::BTreeSet::new();
            collect_checked_callees(&events, &mut Default::default(), &mut calls);
            calls
        });
        eprintln!("summary reuse size={size}, dependency work={work}");
        assert_eq!(calls.len(), size);
        assert!(calls.contains(&format!("callee_{}", size - 1).into()));
        if let Some(before) = previous {
            assert!(
                work <= 5 * before,
                "superlinear summary reuse: {before} -> {work}"
            );
        }
        previous = Some(work);
    }
}

/// A checked tactic in a shared outcome prefix is a dependency of the
/// function, even if its branch-local resource exchange has ended.
#[test]
fn joined_tactic_dependencies_visit_each_shared_prefix_once() {
    for size in [4, 32, 256] {
        let mut core =
            ExecutionProofCore::at_entry(ExecutionState::new(), ExecutionFrontier::default());
        core.retain_joined_return_tactics(0, (0..size).map(|i| format!("shared_{i}")).collect());
        core.execution_evidence = vec![core.execution_evidence[0].clone(); size].into();
        for path in 0..size {
            core.retain_joined_return_tactics(path, [format!("local_{path}")].into());
        }
        let (names, work) =
            crate::instrumentation::measure_deterministic_work(|| core.retained_applied_tactics());
        assert_eq!(names.len(), 2 * size);
        assert_eq!(work, 2 * size);
    }
}
