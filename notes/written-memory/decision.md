# Decision: should `owns` in a resource body mean written bytes? (rows 46 and 95)

**The rule.** In a resource body, plain `owns` means the bytes have been written. Memory that may
be unwritten must say `uninitialized(...)`, the word function contracts already use. `fold` refuses
a body whose plain clause covers bytes not shown written.

**Recommendation:** accept it, and land it as one change, after row 375.

## What it stops

Master proves that `f` returns 1. Compiled with clang 18 at -O1 it returns 0
(`programs/min`). The proof folds `box(&x)` although nobody wrote `x`.

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); }
```

## What changes for someone writing proofs

A body with spare capacity writes two clauses where it wrote one:

```
owns owner->data[0..owner->len];
owns uninitialized(owner->data[owner->len..owner->cap]);
```

A loop that fills an array needs one more invariant: the elements so far are `defined`.

The library contract of `memset` changes, so that what it fills counts as written:

```
before:  owns uninitialized(destination[0..bytes]);
after:   consumes uninitialized(destination[0..bytes]);
         produces destination[0..bytes];
```

`memcpy` keeps its contract. Its destination counts as written when it is named as bytes and
the caller shows every source byte written.

**Existing proofs.** No C program changes. 4 examples change, 3 under `examples/` (+65 / -26
lines) and cJSON's allocator contract (+1 / -1); each edit is listed in `details.md`. So do 39
mdtests (+55 / -53):

| mdtests | Change |
|---|---|
| 29 | only `uninitialized(...)` put around a clause |
| 3 | one clause split in two |
| 4 | the proof |
| 1 | the program: it used `memset` to leave padding unwritten, and now a call does that. The old program is kept as a new test that passes |
| 2 | already expected a refusal, and now get it at `fold` |

## Correct programs it refuses

Master accepts these. I ran every way round given here.

| Program | Way round |
|---|---|
| Folds a plain `owns` before writing the bytes | Fold after the write, or say `uninitialized(...)` in the body |
| Writes `p[j]`, then folds over `p[1]`, where only a fact says `j == 1` | Three `have` lines after the write. None found when both indexes are variables and a call unwrote the element |
| `memcpy` into memory held as `int[2]`, a struct or another typed range that is not a local, then a fold that promises written values | Say `uninitialized(...)` in the body, or name the range as bytes, `(o as (uint8*))[0..8]`, in the contract and the body |
| Stores into memory a caller handed over, then `memset` or `memcpy` of the rest, then a fold over all of it (`o[0] = 1; memset(o + 1, 0, 7);`) | Constant length: fold the stored part into a small resource before the call and unfold it after. Any length: two clauses in the body, `owns *o; owns (o + 1)[0..n];`. A local array needs neither, nor does `memset` first and the stores after |
| A few longer sequences whose last step Click has to search for. One in 71 random programs with loops | Not looked for. Master refuses close variants too |
| Copies partly unwritten bytes into one local array in a loop that reads another at a variable index | None found, in six forms |

**Everyday C.** I wrote 96 small programs of ordinary shapes: out-parameters (`make(&d); use(&d); drop(&d);`),
structs set field by field across helpers, `memset(&s, 0, sizeof s)` then field reads, `calloc`, array
fills, and `read()` wrappers that return a length. The rule loses none: it accepts all 40 that master
verifies, and 17 more. The other 39 verify on neither with the proofs I tried, so they show nothing.
Among those, two whole shapes are untested: filling an array through a helper and then reading it,
and reading one byte back after a `read()` wrapper.

**How often.** I searched 409,000 lines of real C (aws-lc, zstd, mimalloc, ring) by pattern:

- Stores, then a `memset` or copy to a later part of the same buffer: 50 calls, 40 of them
  through a pointer. It is ordinary code, such as RSA padding. How many would need the way
  round depends on their contracts, which I did not write.
- The loop with no way round: none. One loop matched the pattern, but it copies only bytes
  that were written.

These use the new word, so master has no such programs or refuses them:

- A function that borrows `uninitialized(p)`, folds and unfolds it, and never writes it.
  Way round: `consumes` and `produces uninitialized(...)` in place of `owns`.
- A filling loop whose index is not `int32`.
- A body with an unwritten middle between two written parts.
- After a filling loop: lending `p[1]` and then returning the whole range.

## Size and cost

| | Lines |
|---|---|
| Verifier source, without its test files | +4,256 / -393 |
| Rust test files | +569 / -18 |
| Examples, with cJSON | +66 / -27 |
| Documentation | +32 / -6 |
| Contract of `memset` | +2 / -1 |
| Existing mdtests | +55 / -53, in 39 files |
| New mdtests | 152 tests, in 160 files with their C++ captures |

`arena`'s proof needs one line more than the others: Click no longer finds in time that an
element is `defined` when two rewrites are needed, so the proof names the address.

**Speed**, measured by lane 19 on an earlier head, c70a1eee00, against master e3e13af0e9, in work done: the
linux-rbtree proofs, all 26 of which pass, +0.21%; C++ +1.21%; Rust +0.38%; examples +0.90%.
The largest are `owned-vector`, +25.6%, whose bodies now hold two clauses, and `arena`,
+3.8%. Nothing comes near a limit.

**Growth.** I measured one store, branch join, loop, call, and unfold with fold, beside 2, 8, 32 and 128 unrelated
resources, against master with lane 19's fix. Most grow at the same rate or slower. Two results are worse:

- Unfold with fold costs about 11 units more for each unrelated `uninitialized(...)` clause over a parameter
  (1,433 units beside 2, 2,819 beside 128; master 1,262 and 1,388). It asks a query that walks all such
  clauses. Master already asks it on calls, at the same cost. The fix is to index that query by pointer.
- A call lending plain memory, or an unfold with fold, costs a fixed 17,000 to 24,000 units more while an
  unrelated folded resource says `uninitialized(...)`. It does not grow with their number.

## Can it be split?

Not usefully. Everything without the check at `fold` is unsafe: I built that, and 14 mdtests
that must be refused verify. The check alone is sound but refuses 17 correct mdtests and 3
examples, with no word to repair them. A check for constant sizes alone refuses 12 mdtests
and no example, and leaves a false proof with a length `n`.

## How far to trust it

"No false proof found" has been wrong **twelve times** on this branch, seven of them on
26 December, and more than once after I had announced a head. Five of those seven had one shape:
after an `if`, a loop or a `with`, a clause still claimed what was true before its bytes were
left unwritten. In the other two, `create`, and giving an element back to an iterated clause,
made a resource without asking for written bytes as `fold` does.

So I wrote down the one rule for when a clause may claim it, every place that makes or keeps
the claim, and a test on each side of each place: `invariant.md`. No single place enforces
the rule. One could, at the read, but it would refuse correct programs that pass today.

Lanes 3, 20 and 26 each found no false proof in heads that had one. A clean attack is weak
evidence here.

**Checked at 4a6f937b47**, with lane 19's a36cf99360 and aef7dfb08a on top. It includes master d5098900f2 and
lane 12's 78b56884ce.

- All 11,380 tests of the fast suite, all 104 Rust import tests, all 61 examples, Clippy, formatting, and
  the 13 locked linux-rbtree proofs with their insertion and augmentation checks pass. Two lines in one
  function and one in a test were restated for Clippy after that run, with the same meaning.
- The 2,732 programs kept from the last count have the same verdicts as at e0cd0e8d5b: every one
  that is truly false is refused, and 153 correct ones are refused, 144 of them without this branch too. 459 newer ones, most
  about calls given an abstract resource: no false one verifies, and 9 correct ones are refused. Those 9
  leave a loop by `break`; the 3 I tried are refused without this branch too.
- Fact-stability audit: 0 failures. Raise-lower audit: 174 facts. Compared with a count made without this branch
  on an older master, three mdtests have more (+2, +1) or fewer.
- The 241 kernel scaling tests the gate skips: 8 fail, and the same 8 fail on master, with the same growth. The
  work they count is 2% to 7% higher here.
- Lanes 20 and 26 found no false proof in about 5,300 programs at e0cd0e8d5b. Nobody else has attacked
  this commit yet.
- cJSON (33 of 33) and json-c (16 of 16) verify, tested by lane 1 at this commit with aef7dfb08a.
- Not run: the rest of the nightly suite, speed at this commit, and `click expand` on every proof.

More in `details.md`: the other holes, the measurements, and every checked-in proof that
changes.
