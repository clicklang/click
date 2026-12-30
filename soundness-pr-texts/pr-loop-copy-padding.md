# Record a struct assignment that forgets nothing as a write

An invariant could keep the value of a struct's padding across a struct assignment in a loop, though the copy may carry the source's byte. A struct assignment first writes unspecified values over its target. At a loop head no value of the target is cached, so the state after that write equaled the state before it, and the write was recorded nowhere. The result is now always marked as a different state.

Regression: `mdtests/a_struct_assignment_in_a_loop_does_not_keep_its_targets_padding.md`.

Design check
- Part: memory history (fast)
- Why this part: the step that writes unspecified padding must be on the history every read walks; no search is involved
- Fast: no new read; one constant-size mark per struct assignment. No scaling test is added, since the work per assignment does not depend on the program or the state
- Slow: none
- Fact-stable: the mark reads no fact
- Failure: the invariant about the padding byte stays open, as it does for a field

Tests
- The full gate (11,564 tests), 2,609 scaling tests and Clippy pass. Fact stability: 0 failing of 1,053,761.
- `design/`: 194 proofs, the same results as master.
- 1,101 generated programs that master verifies all still verify.
- Not run: the full nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
