# One rule for using a pointer whose block may be freed

Covers rows 412, 413, 414, 416, 417 and 418, and half of 407. **It changes a rule, so the user decides.** All five reasons
are now built as a trial (0f4e14bf53, not for merging), and every number below is measured with it.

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
   last-pass values. Click follows at most 8 steps, then **refuses**. A write that a held resource shows can't touch
   the cell isn't a step. Whether a value is freed is judged where the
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

**What both tests missed.** Our programs are short, and in the harder test only 163 of the 9,472 made this rule search at
all. The first complete trial (e4a3f4c977) counted every store that a held resource rules out as a step. So after a
`free`, setting ten fields of an unrelated struct between `slot[i] = q` and reading `slot[0]` was refused. That's
ordinary code, and it's fixed. I then put 1 to 12 unrelated operations between the write and the read: stores to another
array or a struct, calls, `if`s that store or don't, and writes to a local array. All verify, and so do 160 stores.
Loops and allocations in between are not tested.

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
| A pointer array written at 8 or more unknown indexes before the read | none in the sets; 8 refused, 4 verify | State what the cell holds, or that the indexes differ. Not tried |
| A pointer copied by `memcpy` after a free | none in the normal runs, 4 of 35 in the harder test | **None found.** Click can't yet state that the copy equals the original. Letting reason 5 follow `memcpy` would fix it |
| `*h = get(); free(*h)` in a loop, with `h = &x` | 12 | **None found, and it isn't this rule.** Row 377, already on master, refuses them. The fix is for 377 to see `*h = …` as overwriting `x` |

**Reason 3 matters to few programs.** Without it, 14 more of the 1,083 are refused, all red-black tree rotations.

In the one repository test with the call, the contract also lets the call free the block, so refusing it is arguably right.

## What it doesn't close

- **Lent cells (the other half of row 407).** Two checks at calls: don't lend a cell holding a freed pointer unless the
  contract takes it `uninitialized`, and don't return one the contract doesn't mention. The second must also cover a
  helper that makes, stores and frees a block itself, since its caller never sees a free. Not built here. In lane 26's
  trial the first loses 0 of 126 everyday programs, and 65 of 1,137 where the helper says `owns *y`.
  Until then `o->a = m; free(m); g(o);`, where `g` reads `o->a`, is still accepted, even with both bodies checked.
  **The choice:** leave row 407 open, or add the first check and refuse those 65 programs until their helper's contract
  says `uninitialized` for the cell. The second check's losses haven't been measured.
- **Row 380 and row 406.** There the pointer is still tracked; what Click doesn't know is that the call freed the block.
  The trial refuses 1 of the 7 regressions row 380 fixes, and none of five shapes of row 406 that I tried. So **380 is still needed**.
- **A block a loop replaces inside a resource (row 430).** A loop owns a box holding a block, and each pass frees the
  block and stores a new one. After the loop, a copy of the box's pointer made before it may be freed, but it's still
  accepted. The real version needs this rule: **when a loop frees something, each block its resources held at entry
  counts as possibly freed afterwards, unless the resources it leaves are shown to hold that same block.** An invariant
  such as `b->p == a` shows it, and so should a loop that never writes the cell `b->p`.
  - **A resource with one case, such as a box:** cheap, and an extension of row 380's rule for loops. That rule already
    reads the clauses of each resource the loop was given, once, at the loop's exit. It must also read blocks named
    through a cell (`b->p`), and ask "is it the same block?" where it now asks "could it be?".
  - **A list or other resource with several cases:** asking that stricter question would also refuse correct loops that
    keep the list's first node, because Click can't see which nodes the list holds. This half stays open, as row 406 does.
- **A contract that says `result == a or result == b`.** The result counts as tracked, so it's usable after `free(a)`.
  Treating it as merged from both would close it.
- **A cell freed later in the same loop pass:** row 388.
- **Pointers that were there at entry and may be equal without the contract saying so:** two parameters, two cells
  unchanged since entry, or one of each. With `views b->p; consumes p[0..1]; consumes allocation(p, 4);`, the body
  `q = b->p; free(p); return b->p == q;` is accepted, on master and in the trial, though a caller may pass `b->p == p`.
  With `requires b->p == p` it's refused. Left out on purpose: refusing it would refuse every function that frees one
  parameter and then uses another, unless its contract says they differ. The docs already describe this gap.

## Cost and size

- **A known loss in real code:** a loop that stores a pointer, frees it and then reads the next cell,
  `a[i] = m; free(m); u = a[i + 1] == 0; i = i + 1;`. On the build before the last fixes, lane 7 found 83 of 211 correct
  programs refused that write a cell directly or through another name, nearly all of them writing one index and reading
  another. None of 155 were refused where the cell is set and cleared in the same pass. To be rerun on the final build.
- **Work:** the longest search visited 18 values, over all the sets. But the trial goes past the writes a resource rules out
  one at a time, at every use. The real one must jump past them; see the next section. **That jump is the main risk:**
  if it has to give up earlier than the trial, more code is refused.
- **Size:** the trial is about 500 lines, debugging included, on top of row 412's 488. The real one would drop most of
  412. I estimate 500 to 600 in all, plus 80 to 160 for the call checks.

## Finding the last write that may have changed a cell

| Writes to go past | Today | Needed |
|---|---|---|
| To other fixed indexes, locals, or memory a call can't reach | Click's lookup for a read jumps past them. 160 cost no extra steps | nothing |
| Ruled out only because a held resource owns the cell and another owns the bytes written | One at a time. Master gives up after 4 (`KEPT_STEPS`), and then **allows** the use | a jump |
| To the same resource at an index that may be equal | One step each, with both cases tried | nothing. This is what the limit of 8 is for |

**The jump, designed but not built.** Click keeps a record (`HeldSince`) of since when each folded resource has been left
alone. It's extended at each step, joined where paths meet, and split at loops. Add one entry to it for each held memory range: the
last point where a step may have written it.

- **At a store or call:** find the range that owns the bytes written, by the lookup that exists, and set its entry to this
  point. If the range isn't known, set one shared "unknown" entry. That's a fixed number of lookups per range written.
- **At a use:** find the range that holds the cell, take the later of its entry and the shared one, and read the cell as of that point.
- **When a range is split, folded or handed to a call,** it's a new range, whose entry starts there. Click can step back
  across that one point as it does today, and that counts as a step.
- **Where paths meet:** an entry that is the same on both paths stays, and any other becomes the meeting point. The cost
  is the entries that changed since the paths parted.
- **At a loop:** entries of ranges the loop lists become the loop's start. The others stay.

A missing entry only makes Click look at more steps, so it can lose a proof but never allow a freed pointer. The jump
would also remove master's limit of 4, which today is a way past the check. **What I can't tell without building it** is how
often ranges are split or handed over between a write and a read. Each time costs a step.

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
  tracked pointer, what it was merged from), by program point and cell (the last possible write), by held range (the last
  write to it; this index is still to be built), and by resource argument (reason 3; `owned_composites_by_pointer_argument` exists for owned resources).
  At most 8 steps. Scaling tests: 8, 32 and 128 joins, stores, cells, equal pointers and held resources
- Slow: nothing
- Fact-stable: facts only allow or refuse the use; the term is the same
- Failure: "use of a pointer that may point into a freed allocation", naming where Click lost track of it, or saying
  that the step limit was reached
```
