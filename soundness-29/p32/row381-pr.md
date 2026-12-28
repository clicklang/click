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

Nothing known. None of the 17 correct programs first written for this is lost, none of 66 in a second worker's
set, none of 532 loops in a third's, and no mdtest. (Four correct programs in that third set are lost on the version with
all these rows. All four come from row 380.) An earlier version lost calls that store the new block in memory
(`produces blk(o[0]); ensures o[0] != p`). The change to stored blocks that goes in with this one fixes that.

## Still accepted

- The difference stated between addresses instead of pointers: `ensures address(result) != address(x)`, or
  `address(x) < address(result)`. Only `result != x`, in either order, is looked up.
- A contract that takes the block at `x` and returns one, without saying whether `result` is `x`. Click can't
  tell whether `x` was freed, so pointers into it stay usable while the returned block lives. In the two examples
  known where a compiler gives a wrong result, master already refuses the comparison with the new block. What is
  left is undefined behavior such as `q == 0`, for which no wrong compiled result is known. A follow-up refuses
  the old pointer once the returned block is freed, unless the call returned several blocks that it may be.

Refusing those contracts too would lose correct programs, so this change leaves them. Of 17 written to
test it, 5 would be refused: 4 verify once the contract says what comes back, and 1, a pool that may
recycle the block, has no way round that I found. One of the 283 mdtests whose contracts take an
allocation would be refused as well.

## Checked

On 14454422fe, which holds rows 377 and 380, the stored-block fix and row 381, over master d072f3b1b0:

- `scripts/check.sh`: 11,362 tests passed, then the 5 that run apart.
- Clippy, all targets, warnings refused: one error, `let_and_return` at `kernel/tests/resource_tests.rs:740`. It is on
  master already (#8107) and has its own one-line fix. Nothing else.
- `fact-stability` audit over the proofs whose tests mention `free` or `realloc`: 0 of 56,324 differ.
- `raise-lower` audit over the same proofs: 11 of 11,772 facts fail, the same 11 as without the change.

This change's own commit was not gated apart from the others. Not run: the nightly suite, the red-black tree and the Bitcoin proofs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
