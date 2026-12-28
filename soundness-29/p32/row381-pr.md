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
that the two pointers differ, in either order. If the fact is there, the consumed block is freed.

It also asks whether the returned allocation is shown to be another one that the call took. The call took them as separate
blocks, so this one didn't come back. That covers `put(o, x, y)`, which takes two blocks and says `ensures *o == y`.

It is 78 net source lines, in `src/kernel/functions.rs`.

## What is lost

Nothing known. An early build refused 2 of 107 correct programs in a second worker's set: a call takes `blk(p)`, returns
another block, and gives back an abstract `held(k, p)` that a later call turns back into `blk(p)`. A resource the call gives
back that names the block and may hold it now keeps the block usable
(`mdtests/a_pointer_stays_usable_while_a_named_resource_may_keep_its_block.md`). If the resource doesn't name the block, as
`tok(k)` doesn't, the pointer is still refused. The way round is to name it in the resource.

An earlier version also lost calls that store the new block in memory (`produces blk(o[0]); ensures o[0] != p`). The change
to stored blocks that goes in with this one fixes that.

## Still accepted

- A pointer read again from a cell the call only viewed, when the contract writes the freed block out (row 435, in
  master too). After `tidy(a, p)` with `views o[0..1]; consumes p[0..4]; consumes allocation(p, 16);` and
  `a[0] == p`, a use of `a[0]` is accepted. With `consumes block(p)`, where a resource names the block, it is refused
  (`mdtests/a_viewed_cell_that_holds_a_block_a_call_frees_is_not_usable.md`).
- A resource with a `field` that owns the block: the block isn't noticed as freed (row 421, in master too).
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

On 420c5ddcfc, which holds the stored-block fix and row 381, over master 1fab3c4cb3 (#8137):

- `scripts/check.sh`: 11,416 tests passed, then the 5 that run apart.
- Clippy, all targets, warnings refused: clean.
- `fact-stability` audit over the proofs whose tests mention `free` or `realloc`: 0 of 56,303 differ.
- `raise-lower` audit over the same proofs: 8 of 11,907 facts fail, in 4 tests this doesn't change.

The two changes were checked together, not apart, and without row 380. Not run: the nightly suite, the red-black tree and the Bitcoin proofs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
