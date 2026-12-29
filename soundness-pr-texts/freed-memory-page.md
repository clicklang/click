# Freeing a block through a resource with a named value (#421)

`a1df1bc66d` on `claude/soundness-26-differential-fuzz` (tested as `cb9f3ec0e8`; the last commit changes one docs page). It contains master `5976a08b98`.

**The hole.** You can give a resource a named value (a `field`). When a call took a block through such a resource, Click treated the call as freeing nothing, so the caller could go on using the old pointer. Without a field, the same program was refused correctly.

**Also fixed (433, 434).** Click refused some correct programs that free a block next to a list. Those now verify.

**Size.** 2,594 lines added, 95 removed: 801 of source, 458 of Rust tests, 1,326 of test programs, 9 of docs.

**What it changes**

| Random programs master (`6534df660e`) accepts | Now refused |
|---|---|
| False, fixed-size blocks | 511 of 531 |
| False, variable-size blocks | 172 of 177 |
| Correct, fixed-size blocks | **66 of 803** |
| Correct, variable-size blocks | **21 of 144** |

**A separate check with everyday programs.** Session 21, which didn't write this change, generated 4,381 correct heap programs (setters, swaps, optional members, nested owners, buffers, loops) and compared them with master `5976a08b98`:

| | Programs |
|---|---|
| Master accepts | 2,321 |
| Of those, now refused | **38** (1.6%): 28 loops of row 12, 8 of row 1, 1 each of rows 14 and 15 |
| Newly accepted | **1,178** that master refuses |

The gains are mostly using a pointer after a setter stored it, and freeing one block while holding another owner. The random programs above were built around frees and calls that may clash, so their loss rate is higher.

It also accepts 11 correct variable-size programs that master refuses. 3,000 list programs and 377 everyday ones (C, loops, C++) give the same answers as an earlier master (`f77ae569a6`).

**Correct programs lost, and the way round**

All use a resource with a field. The first two causes explain all 87 random programs above (66 + 21). The others were found by separate tests. Session 21 ran the ways round for 10 and 11.

| | Cause | How many | Can verified C meet it? | Way round |
|---|---|---|---|---|
| 1 | A call looks at one cell while it takes a block | 76 of the 87 (58 + 18) | Yes, a common shape | Unfold and fold again before the call; works for 60 of the 76 |
| 2 | A cell's block is replaced, then a call frees one block and gives another back, then the cell is used | 11 of the 87 (8 + 3) | Yes | None found in general; unfold and fold worked for 2 of the 11. Without a field, master refuses all 11 too |
| 3 | A call takes the whole allocation but only some of its fields, while the caller keeps another resource | 288 in session 12's set | No, only outside functions whose contract says too little | Write `owns *x` |
| 4 | An array split at `n` that ends at `n * 2` | Found by hand | Yes | One piece: `owns q[0..n * 2]` |
| 5 | A block in two or more pieces with nothing bounding its size | 2 in session 12's set | Yes | Add a bound such as `fact n < 1000` |
| 6 | Keeping one block while giving away another, when the size may be too small for the cell it owns | 2 in session 12's set | Yes | Add `fact 4 <= n` |
| 7 | A spare slot at the very end, with only `cap == len + 1` stated | Found by hand | Yes | Add `len < cap` |
| 8 | A 64-bit count times a plain 4: `allocation(q, n * 4)` | 12 of 60 size spellings | No, such a resource can't be folded on master either | Write `n * 4u64` |
| 9 | A block handed over partly under another name for the same pointer | Found by hand | Yes, but unusual | Hand it over under one name |
| 10 | The caller only has a view of something (`views *q`, or a C++ reference) and reads it after a call frees another block | 10 found by session 21 from C++ | Yes | `requires separate(memory(*p), memory(*q))`. `p != q` isn't enough. With `owns *q` nothing is lost |
| 11 | The caller keeps a resource whose body is under a condition, such as `if o != 0 { ... }`, with a view inside | 1 found by session 21 | Yes | State the condition: `requires &r != 0` |
| 12 | A loop stores a new block on each pass through a call whose contract says `ensures o->p == q` | 28 of 679 everyday loops, 54 of 81 aimed at it (session 21) | Yes, in its most ordinary form: `malloc`, fill in, `set(a, t)`. Swapping the new block in and freeing the old one is lost too | Say it through the field: `ensures g.q == q`. Without a field, master refuses it too. Click then no longer catches a use of the old block after such a loop (12 of 12 wrong ones accepted; master accepts 11): the known loop gap. In one nested form this change accepts a wrong loop that master refuses. Master refused the correct version as well. |
| 13 | A call gives back a block owned under a condition that reads a cell (`if (k != 0)` at `o->k`), and the contract keeps the condition only through a field | Found by session 12 | Yes | Say it about the cell: `ensures o->k == old(o->k)` |
| 14 | An owner with an optional member (`owns mb(o->p)`, body `if x != 0 { ... }`); a call swaps a block in and gives the old one back, and the contract names only the field | 1 of 1,585 random; 10 of 10 aimed at it | Yes | Also state the cell: `ensures o->p == q`. Reading `a->p` afterwards verifies without a field, and also when the contract leaves the field out, so this one is a new limit |
| 15 | The caller requires `a->p != 0` of a closed owner with an optional member, writes to its own block, then a helper frees that block | 1 of 1,585 random; 32 of 60 aimed at it | Yes | Unfold and fold the owner after the write, just before the call; or state it through the field (`h.q != 0`) in the helpers and the caller. Without a field, master refuses it too |

*Cause 1.* Click can't see that `o[0]` is outside the folded block:

```
int tidy(int **o, int *x) { int r = *o == 0; free(x); return r; }
int f(int **a, int *q) { return tidy(a, q); }

int32 tidy(int32** o, int32* x) { views o[0]; consumes h: blk(x); ... }
```

Either of these fixes it, just before the call or in `f`'s contract:

```
let { m: mm } = unfold(h); let h = fold(blk(q), { m: mm });
requires separate(memory(a[0..1]), memory(q[0..4]));
```

*Cause 2.* After `pick`, Click no longer knows that `a[0]` is unchanged:

```
void put(int **o, int *y) { free(*o); *o = y; }
int *pick(int *x, int *y) { free(x); return y; }
int f(int **a, int *p, int *q, int *r) { put(a, r); int *n = pick(p, q); drop(n); drop(a[0]); return 0; }
```

I verified `put`, `pick` and `drop` with their bodies, so both causes can happen in complete programs. For cause 2, neither unfolding and folding nor stating the separations helped here.

**In all, a way round works for 62 of the 87** (50 of 66 and 12 of 21). The other 25 are all refused by master too once the field is taken out of the resource. So this isn't a new kind of limit: with a field, master checked less. (I took the fields out with a script, so a few of the 25 may fail because their proofs would need other changes.)

**Extra work.** A call that takes a block through a resource with a field now checks what was freed. Resources without a field already paid for that.

- *Arena example:* about 3.9% more work in all (8.28 million steps instead of 7.97 million). Its 21 calls take 42% more.
- *Where the 42% comes from:* the call opens the resource it takes, then checks each resource the caller keeps against the freed block. Master skipped both when there was a field.
- *Does it grow with the number of kept resources?* Yes, in a straight line: about 457 units for each kept resource, up from 221. So a call costs about twice what it did.

  | Kept resources | 0 | 1 | 4 | 16 | 32 |
  |---|---|---|---|---|---|
  | With a field, master | 385 | 637 | 1,300 | 3,952 | 7,488 |
  | With a field, this change | 764 | 1,271 | 2,642 | 8,126 | 15,438 |
  | Without a field, master | 726 | 2,148 | 6,738 | 34,333 | 93,936 |

  It stays well below the same call without a field, except when nothing is kept (764 against 726).
- *Per block:* my own new test allows such a call up to 150 work units more per block than the same call without a field. It first allowed none. I loosened it when master made the other case cheaper, by reusing work that calls with a field don't reuse yet. The most extra I measured was about 292 units in all, with up to 8 blocks. From 12 blocks the call with a field was cheaper. No limit already in master changes.
- *Later, if wanted:* try to give resources with a field the same saving. I haven't tried it.

**Still accepted wrongly**

- 20 of the false programs with fixed-size blocks and 5 with variable-size ones. All of them involve a loop, most of them a block replaced inside it (row 430, session 23).
- A pointer whose link to the freed block is written only inside a folded resource (row 443). Master has this too. This change closes some ways in and **opens one: beside a plain `free`, which master refuses along with correct programs.** In 12 attempts I found no wrong value, only undefined behavior.
- A call that may replace a block inside something the caller keeps, when its contract doesn't say so (row 437, session 12). The same goes for a call that takes a block and gives one back when its contract doesn't say which one. Master accepts these too; #430 and #437 refuse them.
- A block held in a resource whose body is a `match`, when the call gives back a different one. The old pointer can still be used. Master has this too. It is row 490 (session 7), done on top of this change.
- A call that frees one block and gives another back, when only a `fact` in the returned resource says which cell holds the pointer. It is row 495 (session 21), done on top of this change.
- The caller keeps one cell of a block inside a named child of a resource, and hands the rest of the block to a call that frees it (row 442). Master has this too. It needs an outside function that is given less than it frees: Click refuses to verify such a function's body.

**Tested on `cb9f3ec0e8`.** The full gate (11,490 tests and 5 more), Clippy, and fact stability on the test programs and examples (0 failing of 1,024,890 checks) all pass. The numbers in the first table were measured on the version before the last merge; my program sets give the same verdicts on this one. The nightly suite wasn't run, apart from a few tests by name.
