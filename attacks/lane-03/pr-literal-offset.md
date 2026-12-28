# Keep a literal offset exact when a symbolic one equals it

Click refused this correct function at the call, with "call cannot finish with
unresolved proof obligations" and a pending `separate(…)` goal:

```c
void f(int *a, int k) { a[k] = 0; int *m = mk(); free(m); }   // mk returns a new block
```

with `owns a[0..2]; requires k == 0;`. It passed with `0 <= k and k < 2`, or with
`a[0]` written directly. For an `int` array `k == 1` was refused too.

## Cause

`k == 0` puts `4 * k` in the class of byte offset 0. The equality graph then
marked the whole class as having no exact affine coordinate. Every block has an
address at offset 0, so the new block was marked too, and the check that it is
separate from `a[0..2]` couldn't use its interval index.

## Change

A literal byte offset, as written, is its own coordinate. Only a block with an
address at the symbolic offset itself is marked; `a` still is.

A mark now also follows a block that has since been merged into another. Offset
0's class used to mark the merged block by accident.

This only lets the index answer where it used to say "unknown". The interval
checks themselves are unchanged. No step scans anything new: a merge records one
entry, and a mark follows the short chain of merges.

## Known effect on an open hole

Click can still accept a read of a freed pointer when it was stored at a
variable index and another element was written before the read. That hole is open
on master, including with `k == 0` stated. This change doesn't cause it, but
some programs with it were refused only because the call failed for the reason
above. Those now verify too, along with their correct versions. The fix for that
hole is separate work.

## Tests

- `mdtests/a_write_at_a_known_index_leaves_a_new_block_separate.md`: `k == 0` and `k == 1`.
- Two unit tests in `equality_graph/terms.rs`: only blocks that use the symbolic
  offset are marked, in both registration orders; and `p == a + 4 * k` with
  `k == 0` stays marked in all 24 orders of learning it, for either block order.

`scripts/check.sh` passes (11,412 + 5, merged with master 4a685f8066) and so does Clippy with warnings denied. The nightly
suite wasn't run.

```text
Design check
- Part: equality graph metadata for interval queries (fast)
- Why this part: every ownership boundary at a call asks it
- Fast: keyed by offset node and block; no new scan. No new scaling test
- Slow: nothing
- Fact-stable: no lowering is touched
- Failure: unchanged, the pending `separate(…)` goal
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43KQjZ8S7h38ySBg1xz
