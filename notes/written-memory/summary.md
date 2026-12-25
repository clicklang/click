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
| Source lines added | 147 | 147 | 2,427 |
| Of the 9 bad programs master accepts, refused | 8 | 9 | 9 |
| Closed false proof still possible | **yes**, with a length `n` | none found | none found |
| A body can say `uninitialized(...)` | no | no | yes |
| Correct mdtests refused | 12 | 17 | 0, after the edits below |
| Examples refused | 0 | 3: arena, owned-vector, runtime-int32-allocation | 0, after edits |

The small versions are prototypes, without tests, docs or a version bump. The full count leaves out 164 lines of scaling tests.

**The middle column is the smallest that refuses all 9, but it cannot land by itself:** the three examples hold spare capacity nobody has written, and without the word there is no way to say so.

**What the remaining lines buy:** the word in resource bodies, unwritten bytes remembered when a resource is unfolded, passed or returned, and the same rule in loops (145 lines), threads and mutexes (71) and iterated ownership (61). I have not built a version between 147 and 2,427.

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

Release build, mean of 5 runs:

| | master | full |
|---|---|---|
| arena | 8.28 s | 8.80 s (+6%) |
| owned-vector | 2.54 s | 3.24 s (+28%) |
| all other examples (1 run) | 56.6 s | 57.1 s |

## Correct programs the full version still refuses

- A loop that swaps or moves the pointers its clauses are named by.
- After any copy of possibly unwritten bytes, symbolic ranges no longer count as written for the rest of that function.
- A loop body that hands back unwritten memory that was written when the loop began.
- A resource folded before its bytes are written, unless its body says `uninitialized(...)`. The error names the clause and suggests the word.
