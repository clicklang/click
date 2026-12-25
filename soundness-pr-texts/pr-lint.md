Nightly's Clippy step fails on master with `needless_borrows_for_generic_args` in `src/kernel/assumptions/memory_reasoning.rs`. #7930 introduced it. This passes the closure by value instead of by reference; behavior does not change.

Checks, on master 455f16fe: `cargo clippy --all-targets -- -D warnings` and `cargo fmt --all --check` pass. No tests were run locally for this change.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
