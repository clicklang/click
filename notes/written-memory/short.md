# Should `owns` in a resource body mean written bytes?

Rows 46, 95 and 427. Commit 3815c52e9e, on master 5976a08b98. The long version is `decision.md`.

## What it closes

Master proves that `f` returns 1. Compiled with clang 18 at -O1, it returns 0.

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); }
```

The proof folds `box(&x)`, though nobody wrote `x`. Opening the box then lets it read `x` as if it had
a value.

**The rule.** In a resource body, plain `owns` means the bytes have been written. Memory that may be
unwritten says `uninitialized(...)`, the word function contracts already use. `fold` refuses a body
whose plain clause covers bytes not shown written.

It also closes row 427: a call that leaves bytes unwritten now ends what the caller knew of them under
every equal name, `p + j` included.

## What it asks of existing proofs

39 checked-in files now say `uninitialized(...)`. In most it is this one line:

```
before:  owns data[0..count];
after:   owns uninitialized(data[0..count]);
```

They are 33 mdtests, 3 examples (`arena`, `owned-vector`, `runtime-int32-allocation`), 2 `design/`
proofs and one cJSON proof. Eight more mdtests change for other reasons, and one of those changes its C;
its old program is kept as a new test. No C under `examples/`, `design/` or `integrations/` changes.
A loop that fills such an array
also needs an invariant that the elements so far are `defined`. No `ensures` is removed. Contracts that handed out unwritten memory as written no longer do.

One library contract changes. `memset` now says its destination is written afterwards:

```
before:  owns uninitialized(destination[0..bytes]);
after:   consumes uninitialized(destination[0..bytes]);
         produces destination[0..bytes];
```

## Correct programs that master accepts and this refuses

| Program | Way round |
|---|---|
| **Folds a partly filled buffer** whose body says `owns d[0..cap]`. The everyday one | In the body: `owns d[0..len]; owns uninitialized(d[len..cap]);` |
| Any other fold before all the bytes are written | Fold after the write, or say `uninitialized(...)` |
| Writes `p[i]`, then reads or folds `p[4]`, where only a fact says `i == 4` | Use the name that was written |
| Uses two names for one buffer around a call, a `memset` or a loop, where only a fact says they are equal | Use one name throughout |
| `memcpy` into an `int[2]` or a struct, then a fold that promises written values | Say `uninitialized(...)`, or name the range as bytes: `(o as (uint8*))[0..8]` |
| `memmove` of bytes that may be unwritten, then writes them all and folds | Write them before the copy |
| More than four separate written stretches of one array, across a branch or loop | Give the array separate clauses |
| Owns `p[2..6]` in a loop whose two calls write `p[2..4]`, then `p[4..6]` | Own `p[0..6]`, or swap the calls |
| `consumes k of R(p)`, then a read of `p[0]` under `if (k > 0)` | `observe(k of R(p));` first |
| Before a loop, a call leaves part of an array unwritten. Each pass copies partly unwritten bytes over that part. A call after the loop writes it again | **None in the proof alone.** In the C: copy only the written bytes |
| Copies partly unwritten bytes into one array in a loop that reads another at a variable index | **None found** |
| Leaves one middle byte unwritten in one arm of an `if`, then lends the bytes around it | **Not looked for.** 1 random program in 1,500 |
| A loop with several calls at moving positions, one of them borrowing two pieces | **Not looked for** |

Apart from the first two, I know these mainly from random and hand-made programs. Rust's `Vec` and `std::vector` are unaffected.

The better tracking of written bytes also gains programs. In my two random sets, correct programs that
verify rise from 369 to 1,144 of 1,500, and from 72 to 627 of 645.

## Cost

| Work done, against master | |
|---|---|
| All 171 example and integration files that verify by themselves | +0.9%. Most: `owned-vector` +19%, whose proof changed; `arena` +5% |
| One step beside 128 unrelated resources | mostly equal; the worst are a call beside resources holding pointers, +14%, and a call handing over a resource beside `uninitialized(...)` clauses, +12% |
| A loop beside 128 folded resources | +11% when they say `uninitialized(...)`, else up to +4% |
| Finishing a proof that folds one of many cells | +42% of a small step |
| Unfold and fold beside a folded resource that says `uninitialized(...)` | a fixed 25,000 units, against 1,300; a small loop costs about 500,000 |

Verifier source: +6,014 / -614 lines. 223 new mdtests.

## How far to trust it

The full suite, Clippy and the fact-stability audit pass. Lanes 20 and 21 attacked
a46e26b70e last, this version before two merges with master and one small fix they needed, and got no
false program accepted. But "no false proof found" has been wrong seventeen times on this
branch, most recently on 28 December. Rust loops and generic values are the least tested part.
