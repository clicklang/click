# Remove what the freed-pointer tracking left empty

Since #8365 `cargo clippy --workspace --all-targets -- -D warnings` stops on two lints: a `let` returned at once in `loops.rs` and an empty `if` in `pthread.rs`. This removes both, and two empty `impl` blocks the same change left behind. No behaviour changes.

Checks: Clippy, and a build. The gate runs here.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
