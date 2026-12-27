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

## The price: some correct proofs stop verifying

No checked-in proof, example or mdtest had to change, and cJSON (33 of 33) and json-c (16 of 16) verify. Those two ran together with the pending repair for #8073, because master itself fails one cJSON proof without it. The losses are in new proofs of these shapes. `z` is a cell outside the resource, and the claim is that the resource is separate from it.

| Correct proof now refused | Example | Way round, tested |
|---|---|---|
| Two resources swap buffers, or one is resized or pointed at a new buffer | `swp(p, q);` inside `with`, claim about `*z` after it | Often one line after the block: `have separate(buf(q), memory(*z)) by close();`. Otherwise prove it from the parts, about ten lines |
| The same swap with `unfold`/`fold`, resource with a field | `t = n->data; n->data = *b; *b = t;` | The ten lines, plus `requires separate(memory(*n), memory(*z))`. **None known** for a caller that was told only `separate(l, memory(*z))` |
| Pointer changed in one block, changed back in the next | `n->data = q; n->data = o;` | Both writes in one block. **None known** if the resource must close in between |
| A call needs `separate(cell(p), memory(*q))` while both cells are open | `with (cell(p)) { with (cell(q)) { sc(p, q); } }` | Open `cell(q)` first |
| Both arms of an `if` write to a resource with a field | `if (*q > 0) n->len = 1; else n->len = 2;` | `branch ensuring { ... }` with the claim, proved in each arm |
| `separate` claimed inside the block, after a write there | `n[0] = 1;`, then `have separate(...)` before the block ends | Claim it after the block |
| The resource has a field, and its length is a cell it only views, or an array element | `views *n; owns d[0..*n];`, then any write | Claim it about the resource at entry: `at(function.entry, v)` |
| `observe` repeated in a block after a call that lends part of the contents | `observe(r); a = rd(s); observe(r);` | Leave out the second `observe` |

## How much it closes and loses

My test set of claims made after a `with` block:

| | Master | This change |
|---|---|---|
| False programs accepted, of 372 | 171 | 0 |
| Correct programs verified, of 283 | 278 | 231 |

It loses 48 correct programs and gains 1. This is not a rate for ordinary code: the 283 were picked because an earlier version of this work refused them. All 48 are the first shape in the table above. Each has a tested way round that changes only the proof: one line for 33, the ten lines for 6, and up to ten added `have` lines for 9.

Of the 48, 39 fail slowly, by running out of the proof search budget. In the four that were measured, master never searched: it stopped at the old claim, which is the unsound shortcut. Now the search is reached, and it doesn't find the proof. That search is being looked at separately.

Two other sessions attacked the change with their own programs:

- **Calls after a closed `with`, or on an unopened resource:** 0 of 109 false claims accepted, and 0 of 360 other false claims. The results of 888 older programs did not change.
- **Loops that refold resources, swap buffers and restate separations** (run on an earlier version, `ebd92b35fd`): 0 of 1,543 false programs accepted, where master accepts 78. Across that session's nine sets, 72 correct programs were lost: 42 state `contains` or `separate` inside a `with`, 15 swap buffers, 12 are about stored results and 3 move cells between resources.

## Checks

- **Gate:** the full gate passes (11,335 tests and 5 more), and so does Clippy.
- **Whole repository:** 9,242 mdtests and 195 example and integration files give the same verdicts as master.
- **Cost:** proof work goes down by 0.36% on cJSON. In a loop that refolds a resource and restates 8, 32 or 64 separations of it, work goes up by 4%, 6% and 3%.
- **Slow examples the gate skips:** nothing is lost. `rbtree-augmented` verifies on both. `arena`, `string-get-size`, `rbtree-insert` and `rbtree-erase` fail on master today; with the pending repair for #8073 they all verify, with and without this change. So do the 13 proofs of the Linux red-black tree.
- **Size:** about 1,800 lines of code added and 290 removed in `src`, without tests, comments or blank lines. It adds 78 mdtests and edits nine Rust test files; no check in them was relaxed.

This compares `78b56884ce` with master `7d4cbb6d1c`, which it includes. I rebuilt both in empty folders and got the same results on my test set and the examples above. The example programs are in `ways-round/` and `../closed-scope-set/lost-ways-round/`.

## The choice

1. **Merge it as one change.** This is what I recommend. Every hole above is a false proof today, and the parts depend on each other: the first commit alone refuses nearly every proof that states a separation across a `with` block.
2. **Merge only the row 360 part** (about 130 source lines). It closes reads through an open resource, but the program above stays accepted.
