# Collapse a nested `if` in the shared-opening check

`cargo clippy --all-targets -- -D warnings`, which the nightly runs, fails on master since the shared atomic openings were merged: `clippy::collapsible_if` in `src/kernel/proof/execution.rs`. The two conditions are now one. Behaviour is unchanged.

Checked: Clippy passes on all targets with `--keep-going`, so nothing else is hidden behind this error. `cargo fmt --check` passes. No other tests were run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
