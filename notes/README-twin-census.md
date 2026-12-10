# Retyped-twin key census (placement (A) precondition)

Measured on master 2f4e0e70f4 (2026-12-10) with a local, uncommitted instrumented build.

Method:
- Every term interned as a retyped twin is recorded in a thread-local set, which keeps it alive. A retyped twin is the result side of `MACHINE_OBSERVATION_READINGS` in `kernel_term/machine.rs`, built by `with_machine_observation_type` or the 32-bit arithmetic-observation path.
- `ScalarOperandKey::project_key`/`for_format` log `TWINKEY-IN <caller> <format>` when their `Shared` root is in that set. They are `#[track_caller]`, so the line names their caller.
- `MachineAtom::from_numeric_operand` logs `TWINKEY-ATOM` for the same condition.

Results:
- `twin-in-sites-corpus.txt`: TWINKEY-IN by caller over all 6689 mdtests: 51,921 hits at 69 sites.
- `twin-atom-sites-corpus.txt`: TWINKEY-ATOM by caller and format over the same run.
- `twin-sites-gate-partial.txt`: both tags in the fast-gate lib run. That run stopped at 202/9779 on an unrelated stale-exporter failure.

Decision (coordinator):
- Placement (A), `ScalarOperandKey::Reading{format, root}`, is parked.
- Canonicalizing a twin to its source at key entry is rejected: it repairs a value after it was produced.
- The eventual route is for producers to stop handing twins onward; these files are its inventory.

The #6358 transitional 32-bit branch in `observation_comparisons.rs` `adjust_native_equality` reads `written_comparison_operands()`. That builds old operands with `export_machine_operands`, lazily cached on the predicate leaf, and wraps them as `ComparisonOperand::Written(&OldMachineTerm)`. So it both constructs and reads `OldMachineTerm`, which makes it a deletion blocker for the old-format migration (milestone 4).
