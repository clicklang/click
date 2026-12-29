# Fix two Clippy errors in scaling tests

`cargo clippy --all-targets -- -D warnings` fails on `master` in two scaling tests: `chunks_exact` with a constant length, and `assert_eq!` against a literal `bool`. Both are rewritten without changing what the tests check.

Checks: Clippy with `--all-targets` is clean on current `master` with this change, and formatting is clean. Before the last merge of `master`, both edited tests passed. The full gate was not run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
