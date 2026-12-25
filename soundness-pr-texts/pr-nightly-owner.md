The nightly test of the quantified-owner rule in `tests/rust_import.rs` expected an outdated message. One of its cases adds a `Copy` bound that the Rust source does not have. Since #7888 that bound is refused for itself, before the rule under test is reached, so the test failed on `master`.

The case now expects the refusal of the bound. A new case gives the Rust source the bound for real, so the quantified-owner rule is still tested under a `Copy` bound.

Only the test changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
