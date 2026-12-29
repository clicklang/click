# State a literal pointer distance past the limit instead of failing to lower

`defined((p + a) - (p + b))` with literal offsets farther apart than `ptrdiff_t` holds ended in an internal error. It now states the distance fact that `defined(q - r)` states for any pair, which is false here, so the claim is refused by name. Subtracting null pointers, pointers into different member arrays or pointers inside an element is still refused as before. Since #8183 a rewrite folds literal offsets, so a goal could reach this form and not lower back to itself.

Design check
- Part: lowering of `defined` (fast)
- Why this part: the claim is lowered there, and no proof can state it otherwise
- Fast: reads only the two written pointers' offsets, no facts and no index; no scaling test added
- Slow: none
- Fact-stable: reads no facts; the audit is unchanged
- Failure: "could not establish `defined(...)`"

Tests: two mdtests and one round-trip test. The full gate passes (11,490 tests and 5 more) and Clippy is clean. The raise-lower audit over the whole corpus goes from 33 failing to 31, with no new failure; the fact-stability audit has none. Not run: the nightly suite, the live Rust suite and the expansion audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
