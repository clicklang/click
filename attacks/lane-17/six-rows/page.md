# For your decision: one change that closes eight soundness holes

**What it fixes.** Today `click verify` can accept a false result about a resource that is, or has been, open in a `with` block. The worst case needs no assumptions, no `free` and no unusual C:

```c
int *get(int *s) { return s; }
void put(int *r, int *s) { }
int differ(int *p, int *q) { return p == q; }
int f(int *s) { int *r = get(s); int a = differ(r, s); put(r, s); return a; }
```

Master proves that `f` returns 0 when it is called with a valid pointer. It returns 1. With this change the proof is refused.

| Rows | What Click did wrong |
|---|---|
| 386, 389, 400 | Counted an open resource as something separate from its own contents |
| 313, 346, 348 | Kept an old `separate(...)` after the resource had grown or been pointed at other memory |
| 379 | Lost track of a resource opened before the function's first step |
| 360, 400 | Let the caller read, observe or compare memory of an open resource after a call had taken or freed it |

**What you would notice: some correct proofs stop verifying.** No checked-in proof, example or mdtest had to change. In the outside projects we check, cJSON (33 of 33) and json-c (16 of 16) verify as before. @@CJSON: that was measured before the last fix; confirm on the final head@@

My own test set for claims made after a `with` block gives this:

| | Master | This change |
|---|---|---|
| Correct programs verified, of 283 | 278 | 231 |
| False programs accepted, of 372 | 171 | 0 |

It loses 48 correct programs and gains 1. This is not a rate for ordinary code: the 283 were picked because an earlier version of this work refused them. In all 48, two resources swap buffers, or one is resized or pointed at a new buffer. What fails is always a claim that a resource is separate from one cell; 39 run out of the proof search budget and 9 are search misses. In four of the 39 that another session measured, that step costs about 9,000 work units on master, which finds the old claim and stops there. That is the unsound step. This change searches for a proof instead and reaches the 2,000,000 limit, so these refusals are slow. The search itself is being looked at separately. I wrote and ran a way round for each of the 48, changing only the proof:

- **33:** one line, the claim itself as a `have ... by close()` after the last block.
- **6:** the ten lines in the first row of the table below.
- **9:** up to ten added `have` lines: the claim made earlier or in each arm of an `if`, proved through the other resource that holds the cell, or with the old pointer named first.

Another session's random programs give the same picture. On one set, 266 more correct programs verify than on master and 58 are lost; 47 of those claim something about a resource while its own `with` is open. On its newest set, of loops that refold resources and swap their buffers, master accepts 78 of 1,543 false programs and this change accepts none. In that round 72 correct programs were lost: 42 state `contains` or `separate` inside a `with`, 15 swap buffers in the loop set, 12 are about stored results and 3 move cells between resources. Both rounds ran on earlier versions of this change, from before the last two fixes.

| Correct proof that is now refused | Way round, tested |
|---|---|
| Two resources swap buffers, or one is pointed at a new buffer or resized, and is then claimed separate from a third cell | Prove the claim again from the parts, right after the block: about ten lines (`swap_way`, `move_way`, `grow_way`) |
| Two nested `with` blocks around a call that swaps two buffers, with `separate(...)` first needed at the end | One line after the blocks: `have separate(buf(q), memory(b[2])) by { close(); }` |
| A call that `requires separate(cell(x), memory(*y))`, made while both cells are open | Open `cell(y)` first, or add `have separate(cell(x), cell(y)) by { close(); }` between the two openings |
| The same swap with explicit `unfold`/`fold` | Ten lines again, with the old buffer named `old(*b)`. If the resource has a field, the contract also needs `requires separate(memory(*n), memory(*z))`. A caller that owns both can prove that; one that was only told `separate(l, memory(*z))` cannot (`swapfield_way`, `swapnofield_way`) |
| A pointer is changed in one `with` block and changed back in the next | Put both writes in one block. **None known** if the resource must be closed in between |
| Both arms of an `if` write inside `with` to a resource that has a field | `branch ensuring { owns r: R(n); fact separate(r, ...); }`, with the claim proved in both arms |
| `separate` claimed inside the block, after a write there | Claim it after the block |
| Any write, when a resource with a field takes its length from a cell it only views, or from an array element | Make the claim about the resource as it was at entry: `at(function.entry, r)` |
| `observe` repeated inside a block, after a call gave back part of the contents | Leave out the second `observe`: what the first one stated still holds |

The 48 are in `closed-scope-set/lost-ways-round/`. Each row has a pair of programs in `ways-round/`. All were run on release builds of this change (`78b56884ce`) and of master (`7d4cbb6d1c`), as were the counts from my own test set above.

**Cost.** Proof work on cJSON goes down by 0.36%. @@COST: confirm on the final head@@ In a loop that refolds a resource and restates 8, 32 or 64 separations of it, work is 4%, 6% and 3% above master.

**Size.** About 1,800 lines of code added and 290 removed in `src`, not counting test files, comments or blank lines (2,141 and 310 with comments and blank lines). It adds 78 mdtests. Nine existing Rust test files were edited; no check in them was relaxed.

**Tests.** The full gate (`scripts/check.sh`) and Clippy pass. The gate skips five slow examples (`arena`, `string-get-size` and three red-black trees). @@NIGHTLY: these five fail on master too, for another reason that is being fixed; rerun with that fix@@ My two audits show no new kind of failure. @@AUDIT: another session's audit of every proof in the repository is still running@@

**The choice.**
1. **Merge it as one change.** This is what I recommend. Every hole above is a false proof today, and the parts depend on each other: the first commit alone refuses nearly every proof that states a separation across a `with` block.
2. **Merge only the row 360 part** (about 130 source lines). It closes reads through an open resource, but the program above stays accepted.
