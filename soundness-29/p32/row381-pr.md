# Free a block a call takes when it returns another one

```text
Design check
- Part: symbolic execution of a call, where it decides which allocations it freed (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: for a consumed and a returned allocation the call already compares, up to two exact lookups of
  the fact that they differ. No new scan, and no new scaling test
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`
```

## Problem

```c
int *n = renew(p);      // takes the block at p, ensures result != p
if (q == other) ...     // q == p, so q points into a freed block
```

The contract says that the block at `p` didn't come back, but Click didn't read that clause when it
decided what the call freed. The question stayed undecided, and `q` stayed usable.

## Change

When the call can't tell whether a returned allocation is the consumed one, it now looks for the fact
that the two pointers differ, in either order. If the fact is there, the consumed block is freed. It is
26 net source lines, in `src/kernel/functions.rs`.

## What is lost

**On hold.** Ordinary correct code is lost: a call that stores the new block in memory, with
`produces blk(o[0]); ensures o[0] != p`. The free is then definite, which reaches a defect that is already on
master (`soundness-29/p32/stored-block-lost.md`).

None of the 17 correct programs first written for this is lost, and no mdtest.

## Still accepted

A contract that takes the block at `x` and returns one, without saying whether `result` is `x`. Click
can't tell whether `x` was freed, so pointers into it stay usable. In the two examples known where a
compiler gives a wrong result, master already refuses the comparison with the new block. What is left is
undefined behavior such as `q == 0`, for which no wrong compiled result is known.

Refusing those contracts too would lose correct programs, so this change leaves them. Of 17 written to
test it, 5 would be refused: 4 verify once the contract says what comes back, and 1, a pool that may
recycle the block, has no way round that I found. One of the 283 mdtests whose contracts take an
allocation would be refused as well.

## Checked

On master d5098900f2:

- `scripts/check.sh` passes: 11,328 tests, then 5 more, including all mdtests. Clippy is clean.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 52,665 checks.
  Raise-lower lists 9 facts, as before the change.
- Not run: the nightly suite, cJSON, json-c, rbtree and Bitcoin.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
