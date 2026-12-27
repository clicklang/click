# Row 405: a new block stored in memory, read back at an unknown index

**The hole.** #8079 made Click refuse `q == n` when `n` is a new block and `q`
may be a pointer kept from a freed one. Storing `n` and reading it back at an
index Click doesn't know gets round it:

```c
a[0] = n;
int d = a[k] == q;   /* a[k] is n when k is 0 */
```

Row 403 doesn't cover this, because the block isn't hidden in a resource.

**Choice A: refuse it.** After a new block's pointer is stored, a pointer read
from a cell that may be the same one counts as possibly new.

- Closes: the store itself, a store through a local's address, a store in a loop,
  and a store by a function that is given the new block.
- Checks: another tester wrote 262 false programs, 188 of them mixing this with
  row 403. None is accepted; row 403 alone accepts 142.
- No repo file changes result. The full gate passes.
- Size: 209 lines in the verifier, on top of row 403. It needs row 403.

**Choice B: leave it and document it.** No more correct code is refused. The docs
would say that Click does not notice a new block read back at an unknown index.

## What A costs

Counted against row 403 alone, on programs written around such stores, not
typical code: 11 of 83 correct ones lost, and 28 of 110 that mix the two rules.
The forms, most common first:

| correct code refused after `a[0] = n` | why |
|---|---|
| a loop that calls anything, before or after the store, then `a[1] == q`, unless the loop's `owns` list leaves `a` out (20 of the 28) | Click takes such a loop to change all the function owns |
| `a[k] == q` with `k == 1`, after a call, `if` or loop that renews a resource (8 of the 28) | the stores are looked back through only right after them |
| a loop that writes `a[i]`, or only `a[1]`, even with `0` or `q`; then `a[k] == q` | Click doesn't look back past a loop |
| the same comparison inside the loop that stores | same |
| a loop that only does arithmetic, in two programs | same |
| reading a different field than the one stored | the fields aren't told apart at an unknown index |
| a struct copied to `a[0]`, then `a[k].p` with `k == 1` | only pointer stores are looked back through |
| `memcpy` from `a` to `c`, then `c[1] == q` | same |
| more than 16 stores before the read | the limit of 16 steps |

Not refused: `a[k] == q` right after the store when a fact such as `0 < k` puts
the read elsewhere; a cell overwritten first; a comparison with null; a `q` that
the function owns or views.

The first form is ordinary code. Two ways round it: list in the loop only what it
changes, leaving out the cell compared later (`owns a[0..1];`, or `views a[0..2];`
if it changes none), or read the cell before the loop (`int *x = a[1];`).
For the others the usual way round, not tried on
each, is to compare before the new block is stored, or to own or view `q`'s block.

An option, not done: let Click see that a loop's calls touch no memory. That would
add to the verifier.

**Recommendation: A, if you take row 403.** Refused code needs three things: a new
block, a store of its pointer, and a comparison with a pointer the function was
given but doesn't own. The loop form is the one people would meet. If you want the
smallest verifier, B is reasonable.
