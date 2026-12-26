# Place a cell a call kept once, not once for each read

Since #8046, a read of `a[i]` after a call costs about 13,000 work units, each time it is read:

| work units | before #8046 | master | this PR |
|---|---|---|---|
| 64 rounds of `look(q); r = a[i] == q;` | 359,008 | 948,035 | 338,051 |
| 16 reads of `a[i]` after one call | 69,073 | 217,741 | 16,988 |

## Cause

Naming a read after a call asks the call's record whether the caller kept the cell. Each question
built a context from the recorded premises and placed the cell in the kept ranges again, several
times for each read.

## Change

The answer depends on the call's record, the cell and the width alone, never on the facts of the
context that asks. The record now keeps it.

## Why the answer can't go stale

- It is kept in the call's own record (`CallKeptRanges`): the ranges the caller kept, its remaining
  resources, and the premises that place a cell in them. A record is complete before it goes on the
  call's memory edge, and nothing changes it afterwards.
- The question passes an empty fact context, so the branch that asks can't affect the answer. The key
  is the whole address and the width.
- Forks share the edge, so they share the record and its answers. What a fork learns or does later is
  never part of the question. Another call has its own record, which starts with no answers, even when
  the two compare equal.
- Only `with_residual` makes the record an edge holds, and it starts one with no answers. The one later
  setter, `with_caller_before_transfer`, runs on the record it is made from, before that and before
  any question.

The key doesn't grow with a chain of reads: a loaded value such as `a->n->n` hashes and compares by its
interned id, and so does an index. Hashing visits only the terms of the last displacement's written
sum, as in every other map keyed by an address.

## Relation to #8062

#8062 measures how often the memory index is rebuilt. This PR doesn't touch that index or the cost of
rebuilding it after a call. The two merge without conflict (checked on master e765839095, which includes it).

```text
Design check
- Part: naming a read (fast)
- Why this part: every read after a call needs its version
- Fast: one keyed lookup, by cell and width, in the call's record; the cell is placed in the kept
  ranges the first time only. Scaling test
  `reads_of_a_cell_after_a_call_cost_about_what_they_cost_before_it`, at 8, 16 and 32 reads
- Slow: not touched
- Fact-stable: reads no facts, and gives the same answer as before
- Failure: unchanged
```

## Checked

On master 38480096d4:

- `scripts/check.sh` passes: 11,278 tests, then 5 more, including all mdtests.
- Clippy fails on master already, with 10 errors in `equality_graph.rs`,
  `equality_graph/inputs.rs` and `memory_equality_index.rs`, nine of them unused code left by #8046.
  It reports nothing in the lines this PR changes in the kernel, and stopped before the verifier.
- It doesn't repair `rbtree_erase_color_flips_red_all.click`, which reaches the 2,000,000 limit at
  the `close()` on 3363:57 with and without this PR.
- cJSON: 33 of 33 proofs pass, with 0.63% less work (163,172,897 to 162,142,957 units).
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
