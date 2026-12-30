# Flatten a nested check that Clippy refuses

Clippy fails on `master` since #8303: `clippy::collapsible_match` in `contract_expression_reads_memory` (`src/surface.rs`). Clippy runs only in the nightly workflow, so the pull request's checks did not show it.

The inner `if` moves into the match arm's guard. Behavior is the same: the guard is evaluated in the same order, and when it is false the only arm left is `_ => {}`, which does what the empty branch did.

Checked: `cargo clippy --all-targets -- -D warnings` and `cargo fmt --check` pass. The gate was left to CI; the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
