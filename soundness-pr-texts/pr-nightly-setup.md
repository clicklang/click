Title: Register the cursor scaling test's resources, and drop a needless binding

Test files only. No bound or expected count changes.

- `cursor_execution_load_binding_work_is_deterministic_and_output_sized` built its resources without registering them, which admission has required since #8107. It now uses `indexed_resource_entry`, the helper its neighbours use.
- `src/kernel/tests/resource_tests.rs` returned a `let` binding directly, which Clippy refuses (`let_and_return`), so Clippy stopped on master.

Tests: `scripts/check.sh` and `cargo clippy --workspace --all-targets -- -D warnings` pass, and so does the repaired nightly test. The rest of the nightly suite was not run. Three other nightly scaling tests still fail on master d072f3b1b0, and this change does not touch them: `written_fold_files_its_exchange_beside_owners_and_aliases`, `indexed_store_bounds_preparation_ignores_order_chain_length` and `joining_a_named_invocation_among_256_other_readers`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
