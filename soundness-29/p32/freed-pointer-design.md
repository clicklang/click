# One rule for using a pointer whose block may be freed

Covers rows 407, 412, 413, 414, 416, 417 and 418. A design with measurements, not code. **It changes a rule, so the user decides.**

**Why there are seven rows.** Today a use is allowed unless Click finds that the pointer is freed. So every place where
Click loses track of a pointer, such as a join, a loop, a copy or a store, becomes a way past the check.

## The rule

Once a block may have been freed on a path, using a pointer whose value Click has **lost track of** needs a reason. "Lost
track of" means a value merged where paths meet, a loop's unknown value, or a cell read after a write or call that may
have changed it. Any one of these is reason enough:

1. it's known to be null;
2. it's shown to point into memory the function holds or views, as comparing with a new block already needs (row 383);
3. a held resource says it's null or owned, as `list(p)` does;
4. it's known equal to a pointer Click still tracks, and that one isn't freed;
5. everything it may have come from passes: the stored value and the older one, each arm's value, or a loop's entry and
   last-pass values. Click follows at most 8 steps, then **refuses**.

A pointer Click still tracks (a parameter, a cell unchanged since entry, a call's result) is checked as today. Row 407
also needs two checks at calls: don't lend a cell holding a freed pointer, and don't return one the contract doesn't
mention. A contract that takes the cell `uninitialized` may be lent it.

## What it closes

False programs accepted, from lane 17's and lane 26's sets. "Strict" is reasons 1 and 2 alone, counted with a trial build.

| Set | False | Row 412's build | Strict |
|---|---|---|---|
| Lane 17, all shapes (412 to 414, 416 to 418, half of 407) | 408 | 125 | **0** |
| Lane 26, loops | 64 | 36 | **0** |
| Random array deletions (413) | 62 | 38 | **0** |
| Lane 26, everyday code | 70 | 12 | 12, all lent cells: the call check closes them |

It doesn't cover two parameters, or two cells unchanged since entry, that may be equal without the contract saying so.
That stays as documented.

## What it refuses that is correct

Again strict, so **more than the full rule would**. Reasons 3 to 5 aren't built, so I have no count with them.

| Set | Correct, verify with 412 | Strict refuses | Which reason should help |
|---|---|---|---|
| Programs in the repository that mention `free` or `consumes` | 1,083 | at most 22, and up to 29 more that need reason 3 | 3 |
| Lane 17 | 672 | 65 | 5, for the 48 that use a pointer after a loop that frees |
| Lane 26, everyday | 126 | 14 | 4 for 8 of them |
| Lane 26, loops | 68 | 22 | 5 |
| Random array deletions | 338 | 252 | 5 for most |

- **`free(p); p = 0`, grow-and-replace, `if (err) { free(p); p = 0; }`, list and tree teardown:** no loss in the sets,
  provided reason 3 is built.
- **`if (err) free(p);`, then a use under `if (!err)`:** refused if the proof rejoins in between, as with row 412.
- **Swap-remove:** kept when the function holds the blocks. With an unknown index and blocks it doesn't hold, some stay
  refused. Lane 3's similar trial lost 120 of 845.
- **Way round for an author:** split the proof on the condition, or say in an invariant or contract what the pointer is.

## Cost and size

- **Per use:** at most 8 steps of keyed lookups. **Per free:** nothing. **Per join:** one entry for each local the arms
  changed. Row 412's quadratic case goes away, since no list of joins is visited.
- **Size, estimated:** 400 to 500 lines: reasons 4 and 5 about 120, recording what a merged value came from 80, "a block
  may have been freed" for loops and calls 40, reason 3 about 80, the call checks 80 to 160.

## Compared with going row by row

| | Row by row | This rule |
|---|---|---|
| Lines | about 1,000: 412 is 488, 414 about 210, the others 300 or so | 400 to 500, **replacing** 412 |
| A way of losing track nobody thought of | accepted (unsound) | refused (a lost proof) |
| Limits on looking back | each is a way past | each is a refusal |
| Correct programs lost | few | more, mostly after loops and in arrays |

**Rows 377 and 388 stay.** They decide what a loop pass leaves for the next one, which reason 5 relies on.

**380 and stored+381 don't need 412 or this.** They are rebased on 377 alone and pass the full checks there.

## Recommendation

Build this instead of 412, but count first: a trial with all five reasons, run on every set above. If it still refuses
more than a few everyday programs, come back before going on.

```text
Design check
- Part: checking of C operators on pointers (fast)
- Why this part: every use of a pointer after a free needs the answer
- Fast: "may have been freed" is one flag per state. Lookups are keyed by the pointer's name (null, live object, equal
  tracked pointer, what it was merged from), by program point and cell (the last write), and by resource argument
  (reason 3; whether that index exists is still to be checked). At most 8 steps.
  Scaling tests: 8, 32 and 128 joins, stores, cells, equal pointers and held resources, for uses allowed and refused
- Slow: nothing
- Fact-stable: facts only allow or refuse the use; the term is the same
- Failure: "use of a pointer that may point into a freed allocation", naming where Click lost track of it
```
