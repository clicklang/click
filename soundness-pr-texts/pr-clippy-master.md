# Make master pass Clippy after the caller e-graph change

`cargo clippy --all-targets -- -D warnings` has failed on master since #8046: code that only tests use counts as unused, and two nested `if`s can be joined.

## Change

- Replaying a graph's equality inputs into another graph has no use left outside tests. `EqualityGraph::for_resource_index`, `input_root`, `append_inputs_from` and the enum `AlgebraicSide` are now compiled only for tests.
- The `Input` entries `Pointer`, `PointerReadValue`, `Algebraic` and `Integer` keep their place in the history, which `input_key` and the new-facts diagnostic depend on. In normal builds they become one entry, `Unreported`, without the operands that nothing reads. Test builds keep the operands.
- Two nested `if`s are joined, in `verification.rs` and `memory_equality_index.rs`.

Nothing is deleted, no test file changes, and no verification result should change.

## Checked

On 31f1eb2458: Clippy with the command above has no errors, `cargo fmt --check` and the rustfmt check of `src/scaling_tests` pass, and so do 3,668 gate tests that cover the touched modules and all scaling tests. The full gate and the nightly suite were not run; CI runs the gate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
