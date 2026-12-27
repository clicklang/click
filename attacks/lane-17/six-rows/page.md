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

**What you would notice: some correct proofs stop verifying.** No checked-in proof, example or mdtest had to change. @@CJSON: result on the final head@@

On a test set built to stress this change, master verifies 278 of 283 correct programs and this change verifies 231. It loses 48 and gains 1. Of the 48, 47 swap or resize buffers, which that set does far more often than ordinary code. Of 372 false programs, master accepts 171 and this change accepts none.

On another session's random programs, 266 more correct ones verify than on master and 58 are lost. Of those, 47 claim something about a resource while its own `with` is open. No false program was accepted there either, where master accepted 87 of the newest and 90 of the older ones.

| Correct proof that is now refused | Way round, tested |
|---|---|
| Two resources swap buffers, or one is pointed at a new buffer or resized, and is then claimed separate from a third cell | Prove the claim again from the parts, right after the block: about ten lines (`swap_way`, `move_way`, `grow_way`) |
| Two nested `with` blocks around a call that swaps two buffers, with `separate(...)` first needed at the end | One line after the blocks: `have separate(buf(q), memory(b[2])) by { close(); }` |
| A call that `requires separate(cell(x), memory(*y))`, made while both cells are open | Open `cell(y)` first, or add `have separate(cell(x), cell(y)) by { close(); }` between the two openings |
| A pointer is changed in one `with` block and changed back in the next | Put both writes in one block. **None known** if the resource must be closed in between |
| Both arms of an `if` write inside `with` to a resource that has a field | `branch ensuring { owns r: R(n); fact separate(r, ...); }`, with the claim proved in both arms |
| `separate` claimed inside the block, after a write there | Claim it after the block |
| Any write, when a resource with a field takes its length from a cell it only views, or from an array element | Make the claim about the resource as it was at entry: `at(function.entry, r)` |
| `observe` repeated inside a block, after a call gave back part of the contents | Leave out the second `observe`: what the first one stated still holds |

Each row has a pair of programs in `ways-round/`. All were run on master and on this change.

**Cost.** @@COST: cJSON on the final head@@ Proof work stays within about 7% of master in functions whose loop refolds a resource and restates 32 separations of it.

**Size.** About 1,700 lines of code added and 270 removed in `src`, not counting test files, comments or blank lines (2,014 and 285 with them). It adds 72 mdtests. Nine existing Rust test files were edited; no check in them was relaxed.

**Tests.** @@GATE: result on the final head@@ The gate skips five slow examples (`arena`, `string-get-size` and three red-black trees). @@NIGHTLY: result against current master@@

**The choice.**
1. **Merge it as one change.** This is what I recommend. Every hole above is a false proof today, and the parts depend on each other: the first commit alone refuses nearly every proof that states a separation across a `with` block.
2. **Merge only the row 360 part** (about 130 source lines). It closes reads through an open resource, but the program above stays accepted.
