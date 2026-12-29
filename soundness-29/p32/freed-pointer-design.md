# One rule for using a pointer whose block may be freed

Covers rows 412, 413, 414, 416, 417, 418 and 388, and half of 407. **It changes a rule, so the user decides.** It's built as
a trial, not for merging. Numbers are for 293a2fb733 unless a line names another build. 9459801ea2 is that build with a
faster lookup.

**Why there are seven rows.** Today a use is allowed unless Click finds that the pointer is freed. So every place where
Click loses track of a pointer, such as a join, a loop, a copy or a store, becomes a way past the check.

**Result:** in my sets it closes 199 of the 214 false programs accepted without it. 12 of the other 15 lend a cell that
holds a freed pointer, which needs a second check (row 407). It loses no everyday program tried, 6 of 338 random array
deletions, and 1 of the repository's tests.

## The rule

Once a block may have been freed on a path, using a pointer whose value Click has **lost track of** needs a reason. "Lost
track of" means a value merged where paths meet, a loop's unknown value, or a cell read after a write or call that may
have changed it. Any one of these is reason enough:

1. it's known to be null;
2. it's shown to point into memory the function holds or views, as comparing with a new block already needs (row 383);
3. a held resource is about it, as `list(p)` is;
4. it's known equal to a pointer Click still tracks, and that one isn't freed;
5. everything it may have come from passes: the stored value and the older one, each arm's value, or a loop's entry and
   last-pass values, and what `memcpy` copied. Click follows at most 8 steps, then **refuses**. A write that a held resource shows can't touch
   the cell isn't a step. Whether a value is freed is judged where the
   pointer is used, not where the value came from.

Pointers known to be equal are judged together: if Click knows that one of them is freed, the use is refused.

A pointer Click still tracks (a parameter, a cell unchanged since entry, a call's result) is checked as today.

**What makes swap-remove work.** For `a[k] = p; free(p); a[k] = a[2]; … a[0]`, reason 5 looks at the stored value *as if*
`a[k]` were `a[0]`, and at the older value as if it weren't. In the first case `a[2]` can't be `p`, and in the second
`a[0]` can't.

## Measured

"Without" is the build the trial sits on, with the rule off. Lost means a correct program that verifies without the rule
and is refused with it.

| Set | False programs | Accepted without | Accepted with | Correct programs | Lost |
|---|---|---|---|---|---|
| My sets, all kinds | 607 | 214 | 15 | 1,222 | **6** |
| of these: random array deletions | 62 | 38 | 0 | 338 | **6** |
| of these: everyday code, lane 26 and mine | 73 | 12 | 12 | 141 | **0** |
| My sets with unrelated stores before the use | 243 | 88 | 14 | 690 | **6** |
| The same with unrelated calls before the use | 243 | 82 | 15 | 690 | **6** |
| Lane 7, one shape after another | 258 | 64 | 4 | 1,290 | **60** |
| Lane 7, with padding of four kinds | 688 | 177 | 8 | 688 | **48** |
| Lane 23, random | 383 | not reported | 0 | 817 | 25 refused, some of them maybe without the rule |
| Lane 7, mixed, on 9459801ea2 | 639 | 579 | 0 | 851 | **0** |
| Lane 7, loop indexes, on 9459801ea2 | 700 | not reported on this build | 0 | 410 | **99** |
| Lane 12, on 9459801ea2 | 1,704 | not reported | 0 | 3,258 | **88** |

- **Lane 7's 60 and 48** are three shapes: chains of 7 and of 9 copies, and 9 optional writes. All of them run into the
  limit of 8 steps.
- **Lane 7's 4 and 8 still accepted** are two shapes, `pick` and `pickcell`, where the contract doesn't settle what the call returned.
- **My 15 still accepted:** the 12 that lend a cell, and `F_callee`, `F_next_after_destroy` and `F_copy_after`.

**The repository.** I ran 1,172 of its files **as if every function had already freed a block**, to make losses show. The
rule loses 2 correct ones:

- `a_later_read_is_compared_with_a_block_a_call_may_have_freed`, also refused in a normal run. It needs a clause saying
  what the call leaves in the cell.
- `rbtree_erase_color_flips_red_all`, refused only in this harder run, for the same kind of reason: a cell read after a
  call. It verifies in a normal run.

Lane 23 ran all 8,018 repository verdicts on 9459801ea2's parent builds and found 18 changes: 16 wrong programs
newly refused and 2 correct ones, one of which has verified again since.

## What it still refuses that is correct

| Kind | Count | Way round, leaving the C alone |
|---|---|---|
| Array deletion | 6 of 338 | Split the proof on the index (`if k == 0 { … } else { … }`), on both indexes if there are two. On an earlier build, all 6 that needed a split verified with one |
| More than 8 steps, such as a chain of 7 copies | 3 of lane 7's shapes | State what the last copy holds. Not tried |
| A cell after a call whose contract doesn't say what it holds | 1 repository test | Say it: `ensures *slot == old(*slot)`. Tried: verifies |
| A pointer array written at 8 or more unknown indexes before the read | none in the sets; 8 refused, 4 verify | State what the cell holds, or that the indexes differ. Not tried |
| `*h = get(); free(*h)` in a loop, with `h = &x` | 12 | **None found, and it isn't this rule.** Row 377, already on master, refuses them. The fix is for 377 to see `*h = …` as overwriting `x` |

**Reason 3 matters to few programs.** Without it, 14 more of the 1,083 are refused, all red-black tree rotations.

In the one repository test with the call, the contract also lets the call free the block, so refusing it is arguably right.

## What it doesn't close

- **Lent cells (the other half of row 407).** Two checks at calls: don't lend a cell holding a freed pointer unless the
  contract takes it `uninitialized`, and don't return one the contract doesn't mention. The second must also cover a
  helper that makes, stores and frees a block itself, since its caller never sees a free. Not built here. In lane 26's
  trial the first loses 0 of 126 everyday programs, and 65 of 1,137 where the helper says `owns *y`.
  Until then, a caller may store a pointer in a struct, free it, and lend the struct to a function that reads the cell.
  **The choice:** leave row 407 open, or add the first check and refuse those 65 programs until their helper's contract
  says `uninitialized` for the cell. The second check's losses haven't been measured.
  Two shapes for the second check, both accepted today: a helper that returns the pointer it freed, and one that frees
  what a cell points to and leaves the cell as it was. The check belongs in the callee, so a helper that also clears the
  cell keeps verifying under the same contract.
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
- **A block a call may have given back, once that one is freed.** If a call may return the block it took, and the
  caller then frees the result, the old pointer is dead whichever block came back, but a use of it is accepted. The pointer is still tracked, so this rule doesn't apply. A separate
  follow-up to row 381 is meant to close it.
- **A call's result, when the contract doesn't settle which pointer it is.** It may say `result == a or result == b`, or
  nothing. The result counts as tracked, so it's usable after `free(a)`. These are lane 7's `pick` and `pickcell`.
  Treating the "or" form as merged from both would close that form only. For a contract that says nothing, refusing every
  result that might be the freed pointer would also refuse correct callers. Lane 7 suggests documenting it as a limit.
- **Pointers that were there at entry and may be equal without the contract saying so:** two parameters, two cells
  unchanged since entry, or one of each. Freeing one and then using the other is accepted, on master and in the trial.
  With `requires b->p == p` it's refused. Left out on purpose: refusing it would refuse every function that frees one
  parameter and then uses another, unless its contract says they differ. The docs already describe this gap.

## Cost and size

- **Known losses, by workers' own sets.** In most of them the freed pointer is in one cell and the program reads
  another, and Click doesn't use the fact that the two differ:
  - Lane 12, on 9459801ea2: 88 of 3,258 correct programs, with 0 of 1,704 wrong ones accepted. 80 use `a[k]` and
    `a[1 - k]` with `k` unknown; the other 8 store
    through `h = &x` with the `free` in an inner loop. Those 8 are nested loops getting a limit flat loops already have:
    master refuses the same program without the inner loop, because a store through `h` isn't counted as assigning `x`.
    Way round: assign to `x` by name.
  - Lane 7's loop-index set, on 9459801ea2: 99 of 410, with 0 of 700 wrong ones accepted. 93 fail at the check on the
    next pass and 6 inside the pass. Its generator picks index pairs at random, so this doesn't say how often real code
    is hit.
  - One such shape does look like real code: `a[i] = m; free(m); u = a[i + 1] == 0; i = i + 1;`.
- **Work:** the longest search in my sets visited 15 values. But the trial goes past the writes a resource rules out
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

**A second design, from lane 23: ask what was freed, not what was stored.** This is the plan for the real version. It
isn't built or tested.

1. At a store of a pointer, record the cell under the block the value points into.
2. At a free of a block, or a call that takes it, mark the cells that hold that block as suspects.
3. At a store of a pointer Click has lost track of, the cell is a suspect at once.
4. At a read of `a[k]`, compare it only with that object's suspects, at most 64, and refuse beyond that.
5. Where paths meet, merge the two records by their differences. At a loop head, start empty and use the check below.

Harmless stores then cost a read nothing. **One condition must be met first:** if Click learns only after the free that
two pointers are equal, step 2 has already missed the cell. A store that may reach another object, `memcpy` and struct
copies must carry suspects along too.

## Pointers read in the next pass of a loop

Lane 23's part; the results in this section are its own. A pass may end with a freed pointer still in a cell. The next
pass then reads it, but Click checks the body only once, at a head that says nothing about that cell. Master accepts
a loop whose pass reads a cell, stores a new block in it, and frees that block.

**Rule.** Every pointer cell a pass reads as the head left it is looked up again where the pass ends, by the same search as
any other use. If no reason is found, the loop is refused.

- **Pointers that move:** after `a[1] = a[0]`, what `a[0]` held is looked up too.
- **A cell whose index changes, such as `a[i]`:** the next pass's `a[i']` is compared with each cell this pass wrote and
  left freed. Only facts known at every head (invariants and guard) are used about `i'`.
- **An element visited once:** if `i` is all that changes in the loop's `decreases` measure, no later pass has the same `i`.
- **A cell whose block may change, such as `c[0]` after `c = e`:** the pass may leave no cell freed.
- **When Click can't tell what the pass wrote,** it refuses.

**What it loses:**

- a loop that reads through a changing pointer and leaves some other cell freed, even if the two never meet;
- a loop that leaves an element freed which no later pass reads, when Click can't show that;
- a pass whose reads and moves add up to more than 64 pointer cells.

No way round is known that leaves the C alone, except perhaps stating that the two cells differ, which is untried.

**Cost:** each write of the pass is visited once, and only if a cell read has a changing index or block. There is one
search per fixed cell read, or per cell written when an index changes. The real version should compare once, at the end
of the loop, and read what a measure depends on from the measure itself; the trial looks at its printed form.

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
