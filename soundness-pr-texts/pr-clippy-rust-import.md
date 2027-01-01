# Fix two Clippy warnings in the Rust import tests

`cargo clippy --all-targets -- -D warnings` fails on `master` with two warnings in `tests/rust_import`: `.err().expect(..)` where `expect_err` does the same, and a needless borrow. Both tests keep their meaning.

**Checked.** Clippy is clean for the `rust_import` test target, where these were the only two warnings. The tests themselves were not run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
