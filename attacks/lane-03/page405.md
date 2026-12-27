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
- Checks: 12 programs that should be refused all are; master accepts 8 of them.
  An earlier version also refused all 50 false programs another tester wrote.
  That tester is rerunning them on this version.
- No repo file changes result. The full gate passes.
- Size: 209 lines in the verifier, on top of row 403. It needs row 403.

**Choice B: leave it and document it.** No more correct code is refused. The docs
would say that Click does not notice a new block read back at an unknown index.

## What A costs

On the earlier version, another tester's 83 correct programs written around such
stores lost 11. The forms:

| correct code refused after `a[0] = n` | why |
|---|---|
| a loop that writes `a[i]`, or only `a[1]`, even with `0` or `q`; then `a[k] == q` | Click doesn't look back past a loop |
| the same comparison inside the loop that stores | same |
| a loop that only does arithmetic, in two programs | same; to be recounted |
| reading a different field than the one stored | the fields aren't told apart at an unknown index |
| a struct copied to `a[0]`, then `a[k].p` with `k == 1` | only pointer stores are looked back through |
| `memcpy` from `a` to `c`, then `c[1] == q` | same |
| more than 16 stores before the read | the limit of 16 steps |

Not refused: `a[k] == q` right after the store when a fact such as `0 < k` puts
the read elsewhere; a cell overwritten first; a comparison with null; a `q` that
the function owns or views.

The usual way round, not tried on every form: do the comparison before the new block is
stored, or own or view `q`'s block.

**Recommendation: A, if you take row 403.** The refused code is narrow: it needs
a new block, a store of its pointer, and a comparison with a pointer the function
was given but doesn't own. If you want the smallest verifier, B is reasonable.
