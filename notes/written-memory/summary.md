# Resources that say which bytes are written (rows 46 and 95)

## The hole

Folding a resource hides whether its bytes were ever written. Master at f2cd06594b verifies this closed program (no `extern`, no precondition):

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 f() { ensures result == 1; }      // f folds box(&x); get unfolds it and reads
```

Compiled with clang 18 at -O1 or -O2, `f` returns **0**.

## The decision

**The rule:** in a resource body, plain `owns` means the bytes are written. Memory that may be unwritten must say `uninitialized(...)`, the word function contracts already use.

| | Small: check at `fold`, known sizes only | Small, and symbolic sizes too | Full |
|---|---|---|---|
| Source lines added | 147 | 147 | 2,676 |
| Of the 9 bad programs master accepts, refused | 8 | 9 | 9 |
| Closed false proof still possible | **yes**, with a length `n` | none found | none found since the fix below |
| A body can say `uninitialized(...)` | no | no | yes |
| Correct mdtests refused | 12 | 17 | 0, after the edits below |
| Examples refused | 0 | 3: arena, owned-vector, runtime-int32-allocation | 0, after edits |

The small versions are prototypes, without tests, docs or a version bump. The full count leaves out 196 lines of scaling tests.

**The middle column is the smallest that refuses all 9, but it cannot land by itself:** the three examples hold spare capacity nobody has written, and without the word there is no way to say so.

**What the remaining lines buy:** the word in resource bodies, unwritten bytes remembered when a resource is unfolded, passed or returned, and the same rule in loops (145 lines), threads and mutexes (71) and iterated ownership (61). I have not built a version between 147 and 2,676.

**A hole in the full version, found and fixed.** Until 0538cdc431 it accepted a read of unwritten bytes when a guard in the resource body was settled only later, by a C `if` for example, and that gave a closed false proof. 3871d01981 fixes it in about 280 lines. 69 new attack programs, over C guards, returns, loops, calls, matches, nested resources, hidden pointers and iterated clauses, are all refused, and the 78 correct programs beside them verify. "None found" was wrong once, so read it as what it says. Rust is not tested: its front end is not installed here.

**The first column has a cost too.** Of its 12 refused mdtests, 3 pass after moving a fold or splitting a clause. The other 9 need the missing word, so they would have to expect a refusal until the full version lands.

**Suggestion:** if you accept the rule, land the full version. Take the first column first only if closing most of the hole sooner is worth 9 correct mdtests refused in the meantime.

## What people write

owned-vector, before and after:

```
owns owner->data[0..owner->cap];
```
```
owns owner->data[0..owner->len];
owns uninitialized(owner->data[owner->len..owner->cap]);
```

A loop that fills an array needs one more line:

```
invariant forall (k: int32) { 0 <= k and k < i implies defined(dst[k]) };
```

## Edits under the full version

No C changes. Examples: arena +36/-7, owned-vector +21/-16, runtime-int32-allocation +2/-2.

| Existing mdtests edited | 36 |
|---|---|
| `uninitialized(...)` put around a clause, nothing else | 27 |
| a clause split into written and unwritten parts | 3 |
| proof changed (a fold moved after the store, a step deleted, an invariant added) | 4 |
| already expected a refusal, now refused earlier, at `fold` | 2 |
| went from verifying to refused | 0 |

cJSON and json-c integrations: all pass with no edits.

## Cost of the full version

Release build, CPU time, mean of 6 runs, at 5eded74e99 (last row: elapsed, at 3871d01981):

| | master | full |
|---|---|---|
| arena | 8.99 s | 9.85 s (+10%, noisy: +7% the run before) |
| owned-vector | 2.50 s | 3.19 s (+28%) |
| all other examples except rbtree (2 runs) | 57.0 s | 59.9 s (+5%) |

owned-vector in work units, which do not vary between runs. "Split" is master with the vector's one range written as two, `[0..len]` and `[len..cap]`, without the word:

| | master | master, split | full |
|---|---|---|---|
| its 13 calls | 545,217 | 882,150 | 882,686 |
| finishing | 648,983 | 734,416 | 772,699 |

The cost is real, and nearly all of it is the second range, which master would pay too. Before e81ff1aa35 the calls cost 1,043,628: each opened body searched the two ranges for one inside the other. That saves about 5% of the time. The cost per call does not grow with the number of calls. It does grow with the number of other vectors held, on master as well.

The raise-lower audit reports 2 facts in arena that do not read back to the same term; master has 1, in `arena_free`. The new one is in `arena_pipeline`, from proof lines this branch adds, and is an older defect: `programs/raise-lower/u6.click` shows it on master in a few lines. A second new one was also an older defect, and is fixed. The 438 expansion sites passed at 3871d01981 and were not rerun.

## Correct programs the full version still refuses

- A loop that swaps or moves the pointers its clauses are named by.
- After any copy of possibly unwritten bytes, symbolic ranges no longer count as written for the rest of that function.
- A loop body that hands back unwritten memory that was written when the loop began.
- A resource folded before its bytes are written, unless its body says `uninitialized(...)`. The error names the clause and suggests the word.

## After lane 27's attack (c46056026d)

- Fixed: a guarded `uninitialized(...)` clause was accepted as the written one.
- Fixed: vectors whose length is `unsigned`, `size_t` or `long`, and a struct with an
  array field stored element by element, were refused.
- Repaired in f96efae240, except for `memcpy` into a typed range: `memset` before a fold needs one extra proof step. `memcpy` into memory that is not a
  local is refused at the fold. Master accepts both folds, but already refuses to
  produce or read the same memory.
