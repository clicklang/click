# Keep the name of a cell a call wrote when the call ends a block

```text
Design check
- Part: the index that names a read by the last point at which its bytes may have changed (fast)
- Why this part: every read made after a call needs its name
- Fast: only at the exit of a call that ends a block. The call's write ranges are filed once by their base,
  then each block is looked up by its own. Scaling test `a_call_exit_looks_up_each_block_it_ends_once`
  (8, 32, 128, 512 blocks)
- Slow: none
- Fact-stable: reads no fact. The answer comes from the recorded steps alone
- Failure: none of its own. A block that isn't covered is handled as before
```

## Problem

```c
put(a, p, q);     // frees p, leaves q in a[0]
drop(a[0]);       // refused: missing resource fact owns block(at(<state A>, a[0]))
```

`put` gives back the block at `o[0]`, named by the read of `a[0]` as the call left it. The call then ended
the block at `p`. All pointers passed in by the caller share one storage bucket, so that counted as a
change to every cell reached through any of them, and `a[0]` read afterwards had another name.

## Change

Ending a block changes no byte of another, and the callee held the block it ends. The index already said
so at a call's exit, but only when it was undecided whether the block was freed, and only for a call that
may write memory its contract doesn't name. Now it also holds:

- for a block the call definitely frees
- for a call with named write ranges, if they cover the whole block

The kept name is the one the cell got from the call's effect, after everything the callee may have
written. It is never a name from before the call, so a cell the call rewrote doesn't get its old value
back. Two pointers passed in may be equal, so an ended block that the ranges don't cover still counts as
a change to every cell in the bucket. No fact is published and no new term is made, so
there is nothing new to write in a proof.

It is 60 net source lines, almost all in `src/kernel/primitives/program_point/touches.rs`.

## Effect

- The programs above verify. So does a block named by a cell that the call may only view.
- One false program is newly refused: `a[0] == p`, a call that can only view `a` frees `p`, and then
  `a[0]` is used. `a[0]` is now known to be the pointer that was freed.
- On its own this commit newly accepts `put(a, p, q); u = p == 0; drop(a[0]);`, where `put` takes both blocks and says
  `ensures *o == y`. Master refused it only by losing the stored block's name. The commit for row 381 refuses the use of
  `p`, so the two go in together.
- Nothing tried is lost. A second worker's set has 1,256 false programs: none verifies. 102 more of its correct
  ones verify, and none is lost.
- 9 false programs tried to make a read keep its name although its bytes changed, for example with a second call
  that rewrites the cell. None verifies.

## Still refused

A call that takes a block of 16 bytes and returns `allocation(o[0], 4)`, without saying whether that is the
same block. The returned token isn't found. It is refused on master too, and I haven't looked for the cause.

## Checked

On 420c5ddcfc, which holds the stored-block fix and row 381, over master 1fab3c4cb3 (#8137):

- `scripts/check.sh`: 11,416 tests passed, then the 5 that run apart.
- Clippy, all targets, warnings refused: clean.
- `fact-stability` audit over the proofs whose tests mention `free` or `realloc`: 0 of 56,303 differ.
- `raise-lower` audit over the same proofs: 8 of 11,907 facts fail, in 4 tests this doesn't change.

The two changes were checked together, not apart, and without row 380. Not run: the nightly suite, the red-black tree and the Bitcoin proofs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
