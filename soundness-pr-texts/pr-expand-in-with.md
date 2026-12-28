# Expand a tactic written inside a `have` of a `with` body

```text
Design check
- Part: the source driver of `with` bodies (fast); presentation only
- Why this part: it is where a written `have` is opened, and it did not say which written tactic it was checking
- Fast: sets one source index per written `have`; nothing is read or scanned, so there is no scaling test
- Slow: unchanged
- Fact-stable: lowering is not touched
- Failure: removes an internal error from `click expand`
```

`click expand` on a tactic written inside a `have`, itself inside a `with` block, failed with an internal error that called it a verifier defect: "no checked step reported the selected tactic's source path". The same `have` outside a `with` expanded.

Outside a `with`, the driver marks each written tactic before checking it. Inside one, a `have` was opened without that mark, so the tactics below it had no source path. It is now marked the same way. What verifies does not change.

Tests: an expansion test with one scope, two scopes, and a `have` after an inner scope; each expansion verifies again.

`scripts/check.sh` and Clippy pass on 46e527bda7, before the merge with current master. That merge conflicted only where this change and #8112 each add a test to `expansion_tests.rs`; both are kept. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
