# One rule for using a pointer whose block may be freed

> **Correction (12-28, 06:15 UTC):** a fresh set by another session (1,548 programs, built to stress this rule) lost 96 of 1,176
> correct programs: 16 where two or more calls in a row each promise the field unchanged, 20 that `memcpy` a struct after a free,
> 20 with nine optional settings (limit 8), 40 contrived. False: 64 accepted without the rule, 4 with it. So "loses no everyday
> program tried" below no longer holds. The first two kinds are being added to the trial.
>
> **Second correction (06:25 UTC, from the author):** after a `free`, a pointer stored in an array cell and read back after eight or more
> unrelated struct-field stores is refused, because the trial counts stores that can't touch the cell towards its limit of 8 steps. That's a
> counting fault, being fixed. The sets and the repository's programs were too short to show it (only 163 of 9,472 made the rule search),
> so "2 of 4,924 lost" is weak evidence. New numbers with long programs will follow.

Covers rows 412, 413, 414, 416, 417 and 418, and half of 407. **It changes a rule, so the user decides.** All five reasons
are now built as a trial (e4a3f4c977, not for merging), and every number below is measured with it.

**Why there are seven rows.** Today a use is allowed unless Click finds that the pointer is freed. So every place where
Click loses track of a pointer, such as a join, a loop, a copy or a store, becomes a way past the check.

**Result:** in the sets it closes every false program of these rows except lent cells, which need a second check (row
407). It loses no everyday program tried, 8 of 338 random array deletions, and 2 of the repository's tests.

## The rule

Once a block may have been freed on a path, using a pointer whose value Click has **lost track of** needs a reason. "Lost
track of" means a value merged where paths meet, a loop's unknown value, or a cell read after a write or call that may
have changed it. Any one of these is reason enough:

1. it's known to be null;
2. it's shown to point into memory the function holds or views, as comparing with a new block already needs (row 383);
3. a held resource is about it, as `list(p)` is;
4. it's known equal to a pointer Click still tracks, and that one isn't freed;
5. everything it may have come from passes: the stored value and the older one, each arm's value, or a loop's entry and
   last-pass values. Click follows at most 8 steps, then **refuses**. Whether a value is freed is judged where the
   pointer is used, not where the value came from.

A pointer Click still tracks (a parameter, a cell unchanged since entry, a call's result) is checked as today.

**What makes swap-remove work.** For `a[k] = p; free(p); a[k] = a[2]; … a[0]`, reason 5 looks at the stored value *as if*
`a[k]` were `a[0]`, and at the older value as if it weren't. In the first case `a[2]` can't be `p`, and in the second
`a[0]` can't.

## Measured

"412" is row 412's build, which this would replace. "Before" is the earlier trial, with reasons 1 and 2 only.

| Set | False programs | Accepted: 412 | Accepted: this | Correct, verify with 412 | Lost: before | Lost: **this** |
|---|---|---|---|---|---|---|
| Lane 17, all shapes | 408 | 125 | 7 | 672 | 65 | **0** |
| Lane 26, loops | 64 | 36 | 0 | 68 | 22 | **0** |
| Random array deletions | 62 | 38 | 0 | 338 | 252 | **8** |
| Lane 26, everyday code | 70 | 12 | 12 | 126 | 14 | **0** |
| Lane 26, C++ `try`/`catch` | 22 | 7 | 0 | 23 | – | **0** |
| Lane 3, everyday arrays | – | – | – | 20 | – | **0** |
| Lane 26, loops with two exits that free a list (`while (p != 0 && i < 2)`) | – | – | – | 5 | – | **0** |
| Repository programs that mention `free` or `consumes` | – | – | – | 1,083 | at most 22 | **1** |

**A harder test.** Few programs free something and then do unrelated work, so the sets could hide losses. I ran all 9,472
tests and examples in the repository, and the sets, **as if every function had already freed a block**. 4,924 of the
repository's programs verify; the rule loses **2**. In the sets it loses the same 8 deletions, 4 programs that copy a
pointer with `memcpy`, and nothing else.

For comparison on deletions, lane 3's two trials lose 120 of 845 with none of 117 false accepted (9153dd8e8f), or none
with 14 accepted (3733c5c55c).

**The 7 of lane 17's still accepted:** 2 are closed by row 380, 4 are row 388 (a cell freed later in the same pass),
and in 1 the contract doesn't say whether the block came back. **The 12 everyday ones** all lend a cell that holds a
freed pointer.

## What it still refuses that is correct

| Kind | Count | Way round, leaving the C alone |
|---|---|---|
| Array deletion where the index must be split into cases | 6 of 338 | Split the proof on the index (`if k == 0 { … } else { … }`), on both indexes if there are two. Tried: all 6 verify |
| Array deletion with more than 8 steps | 2 of 338 | Splitting fixes one. Both verify with a limit of 12 |
| A cell after a call whose contract doesn't say what it holds | 1 repository test | Say it: `ensures *slot == old(*slot)`. Tried: verifies |
| A cell inside a folded resource, across a loop that doesn't list it | 1 repository test | Keep the resource open across the loop. Tried: verifies |
| A pointer copied by `memcpy` after a free | none in the normal runs, 4 of 35 in the harder test | **None found.** Click can't yet state that the copy equals the original. Letting reason 5 follow `memcpy` would fix it |
| `*h = get(); free(*h)` in a loop, with `h = &x` | 12 | **None found, and it isn't this rule.** Row 377, already on master, refuses them. The fix is for 377 to see `*h = …` as overwriting `x` |

In the one repository test with the call, the contract also lets the call free the block, so refusing it is arguably right.

## What it doesn't close

- **Lent cells (the other half of row 407).** Two checks at calls: don't lend a cell holding a freed pointer unless the
  contract takes it `uninitialized`, and don't return one the contract doesn't mention. The second must also cover a
  helper that makes, stores and frees a block itself, since its caller never sees a free. Not built here. In lane 26's
  trial the first loses 0 of 126 everyday programs, and 65 of 1,137 where the helper says `owns *y`.
- **Row 380 and row 406.** There the pointer is still tracked; what Click doesn't know is that the call freed the block.
  The trial refuses 1 of the 7 regressions row 380 fixes, and none of five shapes of row 406 that I tried. So **380 is still needed**.
- **A contract that says `result == a or result == b`.** The result counts as tracked, so it's usable after `free(a)`.
  Treating it as merged from both would close it.
- **A cell freed later in the same loop pass:** row 388.
- Two parameters, or two cells unchanged since entry, that may be equal without the contract saying so. That stays as documented.

## Cost and size

- **Work:** the longest search visited 18 values, over all the sets. The trial walks the list of recorded steps, though, so its time
  isn't a measure of the real thing. The real one must find a cell's last possible write by lookup, and it needs scaling
  tests. **That index is the main risk:** if it has to give up earlier than the trial, more arrays are refused.
- **Size:** the trial is about 500 lines, debugging included, on top of row 412's 488. The real one would drop most of
  412. I estimate 500 to 600 in all, plus 80 to 160 for the call checks.

## Compared with going row by row

| | Row by row | This rule |
|---|---|---|
| Lines | about 1,000: 412 is 488, 414 about 210, the others 300 or so | 500 to 600, **replacing** 412 |
| A way of losing track nobody thought of | accepted (unsound) | refused (a lost proof) |
| Limits on looking back | each is a way past | each is a refusal |

## Recommendation

Build it instead of 412. Land 380, and the stored-block fix with 381, now and on their own: none of them depends on this.

```text
Design check
- Part: checking of C operators on pointers (fast)
- Why this part: every use of a pointer after a free needs the answer
- Fast: "may have been freed" is one flag per state. Lookups are keyed by the pointer's name (null, live object, equal
  tracked pointer, what it was merged from), by program point and cell (the last possible write; this index is still to
  be built), and by resource argument (reason 3; `owned_composites_by_pointer_argument` exists for owned resources).
  At most 8 steps. Scaling tests: 8, 32 and 128 joins, stores, cells, equal pointers and held resources
- Slow: nothing
- Fact-stable: facts only allow or refuse the use; the term is the same
- Failure: "use of a pointer that may point into a freed allocation", naming where Click lost track of it, or saying
  that the step limit was reached
```
