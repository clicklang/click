# Fix three Clippy findings in test files

`cargo clippy --workspace --all-targets -- -D warnings` stops on three lines of `master`, all in tests: a cloned one-element array, `.err().expect(…)`, and `chunks_exact(2)`. This rewrites each as Clippy suggests. No test checks anything different.

Ran: Clippy on the whole workspace, and the changed tests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
