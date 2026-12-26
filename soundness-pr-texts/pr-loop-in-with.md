Title: Check a loop written directly in a `with` block

`with(cell(p)) { loop { ... } }` always ended in "internal error: no checked proof driver accepts this proof script's shape". The same loop inside a `branch` inside the block worked. The step for `with` blocks had no case for `loop`. It now checks the loop on the opened resource and joins its exit back to the block, as it already does for a proved step.

**Can a `break` or `return` skip restoring the resource?** I found no way. 14 hand-written false programs are all refused, among them:
- a loop that breaks out with the resource's fact false: refused where the block restores it (`fold(two(p))` requires an exact body fact);
- a loop that returns on some or all paths with the fact false: refused with "an opened resource body must be restored with fold before completing the proof";
- the same inside an `if` arm, in the second of two loops, and in a nested loop.

**Still refused though correct:** a loop inside `with` that returns on one path and continues past the loop on another. The message is the "must be restored with fold" one. Master already refuses the same thing when the loop is in a `branch` in the block. Writing `unfold(R(p)); loop { ... } fold(R(p));` in place of the `with` block often works (8 of 13 random programs refused this way).

```text
Design check
- Part: the proof driver for `with` blocks (fast)
- Why this part: it decides how each written tactic in the block is checked; it adds no reasoning
- Fast: calls the existing loop check once and the existing join once. No new lookup or scan, so no new scaling test
- Slow: not touched. `click expand` works on such a loop and the result verifies (a_loop_in_a_with_body_expands_in_its_written_scope)
- Fact-stable: lowering is not touched
- Failure: the loop's own refusal, or the restore's refusal naming the missing fact
```

**Checks:**
- `scripts/check.sh` with Charon: 11,238 tests passed, and the 5 separate fixture tests.
- The 350 expansion tests: pass.
- Both audits: the same recorded entries as master 1a66d52592.
- 618 checked-in `.click` files: the same result as that master, 385 accepted by both.
- Clippy: only the error already in master (`claims.rs:4001`), which stops it before the targets that build on the `click-verifier` library.
- Not run: the nightly suite, cJSON, and random programs for this change.

Size: +25 in the verifier, +169 in tests. No existing test or expected output changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
