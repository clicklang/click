# Decision: should `owns` in a resource body mean written bytes? (rows 46, 95 and 427)

**What goes wrong today.** Master proves that `f` returns 1. Compiled with clang 18 at -O1 it
returns 0 (`programs/min`). The proof folds `box(&x)`, though nobody wrote `x`.

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); }
```

**The rule.** In a resource body, plain `owns` means the bytes have been written. Memory that may
be unwritten must say `uninitialized(...)`, the word function contracts already use. `fold` refuses
a body whose plain clause covers bytes not shown written.

**The edit it asks for**, here in `examples/runtime-int32-allocation`:

```
before:  owns data[0..count];
after:   owns uninitialized(data[0..count]);
```

**Recommendation:** accept it.

## What changes for correct programs

**Gains.** The new rule comes with better tracking of what was written, so correct programs verify
that master refuses. In my two random sets master can read, of the correct programs in each:

| Set | Master verifies | This change verifies |
|---|---|---|
| Two names for one buffer, with branches (1,500) | 369 | 1,144 |
| Calls that take and give back pieces (645) | 72 | 627 |

One program goes the other way. In lane 20's 4,000 programs, kept as correct,
281 are gained and 4 correct ones lost. In a newer set of its, 362 of 720 correct
programs verify, against 217 on master. Such sets aim at this rule, so expect less in ordinary code.

A set by lane 20 shows the other side: it folds at random, so it often folds bytes nobody wrote.
There, 56 of the 175 correct programs that master verifies are refused. **None of the 56 is a true
loss.** In each, a byte really is unwritten at the refused `fold`, for at least some inputs. Saying
`uninitialized(...)` in the body repairs 41. The other 15 read a written byte back out of the
resource (10) or fold and unfold in a loop (5), so they need more than that.

**Losses.** Master accepts each of these and the new rule refuses it, unless the table says otherwise.

| Program | Way round |
|---|---|
| **Folds a partly filled buffer**, where the body says `owns p->d[0..p->cap];`. Every such resource must change | In the body: `owns p->d[0..p->len]; owns uninitialized(p->d[p->len..p->cap]);`. See below |
| Any other fold of a plain `owns` before all its bytes are written | Fold after the write, or say `uninitialized(...)` in the body |
| Writes `p[i]`, then reads or folds `p[4]`, where only a fact says `i == 4`. The reverse works | Read or fold under the name that was written |
| `memset(*h, ...)`, then a store through `p` and a read through `*h`, where a fact says `*h == p` | Use one of the two names throughout |
| Copies with `memcpy` into memory held as `int[2]` or a struct, then folds a promise of written values. This includes a struct whose padding was written by hand. 1 of 4,000 | Say `uninitialized(...)` in the body, or name the range as bytes, `(o as (uint8*))[0..8]` |
| Copies bytes that may be unwritten with `memmove`, writes them all, then folds the memory | Write them before the copy. Every written claim ends at such a copy |
| Gets part of an array back from a call, then uses `y[i]`, where one fact says `y == p + k` | Use a name the array is held by. The array is whole again after the call, and master refuses this access to a whole array too |
| Names one buffer both `p` and `q`, with `q == p`, and uses both around a call, a `memset` or a loop. 3 of 4,000 | Use one of the two names throughout |
| Leaves one byte in the middle unwritten in one arm of an `if`, then lends the bytes around it to a call that may write them | Not looked for. One program in 1,500 |
| Owns `p[2..6]` in a loop whose two calls write `p[2..4]`, then `p[4..6]`. One of 1,000 | Own `p[0..6]`, or swap the calls |
| More than four separate written stretches of one array, across a branch or loop | Give the array separate clauses |
| A call takes written memory and gives it back unwritten, then a loop owns the whole array | Leave the array out of the loop's `owns`. Master refuses these too |
| `memset` that ends in the middle of an element, across a branch or loop | None. Master refuses these too |
| `requires 0 <= k; consumes k of R(p);`, then a read of `p[0]` under `if (k > 0)` | `observe(k of R(p));` first |
| Splits one array between two equal pointers inside an `if`, then reads it through the other pointer | Not looked for. Master refuses the same code without the `if` |
| A loop with several calls at moving positions, one of them borrowing two pieces | Not looked for |
| Copies partly unwritten bytes into one local array in a loop that reads another at a variable index | None found, in six forms |
| Before a loop, a call leaves part of an array unwritten. Each pass copies partly unwritten bytes over that part. A call after the loop writes it again | None in the proof alone. In the C: copy only the written bytes, or make one such copy before the loop too |

**Partly filled buffers** are the everyday loss. The new body verifies with a push loop, growing the
buffer, a call that fills more (given the array, a start and an end), and a hand-written C++ buffer.
A filling call given `d + len` and `cap - len`, as `read` is, can't be proved with the simple proof I
tried, on master either. Rust's `Vec` and `std::vector` are unaffected: Click's contracts for them
hide the spare capacity. Of 11 checked-in files with a buffer and a length, one had to change,
`owned-vector`. In the other 10 the caller hands over a buffer it has written in full.

## Checked-in proofs it changes

**39 checked-in files need `uninitialized(...)` added:**

| Why the memory may be unwritten | Files |
|---|---|
| Tests about unwritten bytes: they fold them on purpose, to show that folding or unfolding does not write them | 17 mdtests |
| Fresh heap memory, folded before it is written | 11 mdtests; `runtime-int32-allocation` (example); `shared_parent` (`design/`); one cJSON proof (`integrations/`) |
| Storage of a C++ object before its constructor runs | 5 mdtests |
| A buffer with spare room | `owned-vector` (example), `shared_log` (`design/`) |
| An arena's free cells | `arena` (example) |

The three examples change by +65 / -26 lines, the two `design/` proofs by +38 / -20, and the cJSON
proof by one line. In the mdtests it is nearly always the one line above.

**Do any contracts promise less?** Yes, where they promised too much. An allocator, `arena`'s new
region and a vector's spare room no longer hand out unwritten memory as written. A caller that
reads such memory without writing it is now refused. `arena_read` also asks that the cell it reads
was written. Two contracts promise more: `vector_copy` and `arena_write` now say what they wrote.
No `ensures` was removed.

Eight more mdtests change without it. Four are still refused, with a new message. Four have proof
steps added or removed, and one of those changes its C: it used `memset` to leave padding
unwritten, and a call now does that. The old program is kept as a new test. All 41 mdtests together
are +61 / -57 lines, and there are 223 new ones.

No C under `examples/`, `design/` or `integrations/` changes. The largest kind of edit is a vector's spare room:

```
before:  owns owner->data[0..owner->cap];
after:   owns owner->data[0..owner->len];
         owns uninitialized(owner->data[owner->len..owner->cap]);
```

A loop that fills an array also needs one more invariant, that the elements so far are `defined`.

**Library contracts.** One changes, `memset`:

```
before:  owns uninitialized(destination[0..bytes]);
after:   consumes uninitialized(destination[0..bytes]);
         produces destination[0..bytes];
```

`memcpy` keeps its contract. Its destination counts as written when it is named as bytes and the
caller shows every source byte written.

## Size and cost

| | Lines |
|---|---|
| Verifier source, without its test files (52 files) | +6,091 / -639 |
| Rust test files (14 files) | +1,179 / -30 |
| Documentation | +32 / -6 |

| Work done, against master | |
|---|---|
| Checked-in proofs, all together | 0.9% more, over the 171 example and integration files that verify by themselves. Most: `owned-vector`, 19%, whose proof changed; then `arena`, 5% |
| One step beside 128 unrelated resources | Mostly equal, up to 3% more. A branch up to 7% more. A call beside resources holding pointers 14% more. A call that hands over a resource beside 128 `uninitialized(...)` clauses 12% more. A call beside folded resources that say `uninitialized(...)`, less than half of master's |
| Folding a resource that holds a pointer | 105 units more, a third, whatever else is held |
| Finishing a proof that folds one of many cells | 42% more of a small step |
| A loop beside 128 folded resources | 11% more when they say `uninitialized(...)`, else up to 4% |
| A loop beside unrelated cells or buffers | 3 to 5% less |
| Unfold and fold, for each unrelated `uninitialized(...)` clause | About 6 units more; 2 on master |
| Unfold and fold beside a folded resource that says `uninitialized(...)` | A fixed 25,000 units, against 1,300. A small loop costs about 500,000 |

By the test lane 21 wrote, "no row grows faster than master", the rows for one step, finishing,
the loop and unrelated clauses fail.

## Three choices to know about

**A stricter rule was tried and measured.** It would let a clause claim written bytes only where one
clause held all of them. On 1,200 random programs and the regression tests it caught nothing extra
and refused 142 more correct programs out of 574. I left it out.

**A softer rule was tried too:** allow the fold, and refuse the call that passes the resource on.

| | The rule | Softer, checked at calls only |
|---|---|---|
| Correct checked-in files refused until edited, of 22 | 22 | 6 |
| Wrong programs accepted: new tests, of 122 | 0 | 18 (master: 24) |
| Wrong programs accepted: older tests that master refuses | 0 | 14 |

To be sound it would also have to check at every return, loop, unfold, borrow from the folded
resource, and fold into another one. Of the 22 files it would then save 11, and each of those only
folds a resource and unfolds it at once. Allocators, vectors and arenas return the resource, so they
would need the same edit as now. A prototype with most of those checks still missed returns.

**One duty is on the code, not on a check.** Inside the verifier, a clause that is taken apart and
rebuilt must keep its `uninitialized`. Every place I found goes through one function that does, but
nothing stops new code from skipping it.

## How far to trust it

"No false proof found" has been wrong **seventeen times** on this branch. The last was on
28 December, in code written that day for Rust and C++ values of unknown size, after the full suite
and 6,690 false programs of mine had passed it: a loop made an object with one unwritten field count
as written. It is fixed, and 982 new false programs aimed at it are refused. The sixteenth, a call's loss that
did not reach a pointer named `p + j`, is in master too, and this change closes it (row 427). Each
time, some lane had already found nothing, so a clean attack is weak evidence. `invariant.md` states the one rule for when a clause may claim written bytes, every place
that makes or keeps the claim, and a test on each side of each place.

**One more fault, found by reading the code.** A mark that says "no clause here proves its bytes
written" was left out when two memory states were compared, so the mark could be lost. The fault was
in this branch only. I found no false program that got through: 512 aimed at it were refused before
the fix too. It is fixed in 58aa2b1fea, with a test that fails without the fix. The comparison now
lists every field, so a new field can't be forgotten without the compiler saying so.

That commit also repairs a loss lane 20 found: four correct C++ programs, with one loop inside
another that borrows an object's field and writes another local variable, were refused. The smallest
of them and its variants verify again, and lane 20 confirmed all four.

**Checked at 55a0689017**, which includes master 5976a08b98. All checks below ran on it. The costs above
come from an earlier version, and measuring them again changed none of them.

- The full suite passes, 11,531 tests, and so do the 567 scaling tests outside it. Clippy is clean, and
  the fact-stability audit finds no failure.
- Of the 243 nightly tests I picked as closest to the change, 242 pass. The other,
  `charon_vector_loan_proofs_expand_and_replay`, fails on that master too, with the same error.
- Lane 20 rechecked 3815c52e9e, the version before the last repair: no false program accepted, none lost against a46e26b70e, the version
  before two merges with master and a small fix they needed. On that version, of its 82 mutex
  programs, 17 verdicts changed. All 82 now match master, checked on one version before and
  one after the master this is based on.
- Lane 21 rechecked a46e26b70e too, the coordinator reports: no false program accepted, none lost.
- The second repair below was attacked only with changed contracts of one Rust example. Lane 20 could not
  reach it from C++.

**Two repairs since 58aa2b1fea**, both to faults of this branch only. The merge needed one more: master's
new test for "the same memory under another name" skipped memory held as `uninitialized(...)`.

- Folding one element of an array looked through every equal pointer held. Lane 3 found it. The work is
  now flat, except when nothing shows the element written.
- Two Rust proofs in `design/`, which drop an enum and a composed value of unknown size, were refused.
  They verify again, with tests for the cause.

| Who looked, at bb43eea77f unless noted | False programs | Accepted |
|---|---|---|
| Lane 26, random | part of 21,000 programs, false and correct together | 0 |
| Lane 17 | about 10,400 | 0 |
| Lane 20, random and near misses | 8,762 | 0 |
| Lane 7 | 3,216 | 0 |
| Lane 7, on 502182d6bb | 450 | 0 |
| Lane 23, blind | 795 | 0 (master: 51) |
| Lane 1, on 13e667f89e, which had that hole | 15 | 0 |
| Lane 20, on 502182d6bb with its row 432 fix | 5,261 and 740 older ones | 0 |
| Lane 20, random, on 028ce2bd57 | 720 | 0 |
| Lane 20, random, on 58aa2b1fea | 720 | 0 |
| Lane 20, C++ templates and C, on a46e26b70e, alone and with its row 432 fix | 1,170 and 40 older ones | 0 |
| Lane 20, changed contracts of a Rust enum's drop, on a46e26b70e | 9 | 0 |
| Lane 20, two names for one array around calls, on 3815c52e9e | 636 | 0 |
| Lane 20, C++ templates and C again, and observed counts, on 3815c52e9e | 1,184 | 0 |
| Lane 21, new C loops, on 58aa2b1fea | 847 | 0 |
| Lane 20, on 028ce2bd57 with its row 432 fix | 2,810 | 0 |
| Lane 21, generic C++ objects and loops, on 028ce2bd57 | part of 940 programs | 0 (13e667f89e: 112) |
| Lane 21, older C and C++ sets, on 028ce2bd57 | part of about 1,140 programs | 0 through this rule. Constructor contracts still let some through; that is row 448, fixed separately |
| Mine, on 502182d6bb | 8,155 | 0 |
| Mine, the same sets on 55a0689017 and the versions before it | 6,690 | 0 |
| Mine, generic C++ objects and loops, on 58aa2b1fea | 982 | 0 (13e667f89e: at least 156) |
| Mine, aimed at the lost mark, on 58aa2b1fea | 512 | 0 |

**A gap I found late.** I had not run the `design/` proofs. Lane 3 did, and three failed. One was a
mistake of mine: a Rust `for` loop over a generic `Vec` was refused. It is fixed. I now
run them on every version. Of 193, 165 verify. The other 28 fail on master too when run alone, so they
show nothing.

Random programs covered little of C++ or Rust. Generic objects inside one another, and arrays of them,
are not tested, because Click refuses such programs. For Rust loops I have only small programs
written by hand.

**Still open**

- **Order of landing:** the lock rule (rows 380 and 381), row 425 and the freed-pointer fix are on
  master and in this version. This can go next, then lane 20's row 432. The fix for row 481 is in too.
- The new rule adds one pass over the memory a loop holds, each time a loop starts. The work counter
  does not see it. Loops on master already make two such passes.
- The raise-lower audit over the whole repository (can each fact of a proof be written back as source)
  fails 33 facts of 201,385, all of them failing on master too, which fails 34. Rounds before this
  commit did not include it; lane 3 ran it and found the two failures 55a0689017 repairs.
- After merging master 9e5555f7cd (b08b4506b8): the suite (11,536 tests), Clippy, fact stability, the
  raise-lower audit (37 failing, master 38) and the `design/` proofs were run again and are clean.
- Lane 20 checked 55a0689017 and found no false program accepted. Its and lane 21's older sets were last run on the commits named above.
- Not run: the rest of the nightly suite, and `click expand` on every proof.

**Can it be split?** Not usefully. Everything without the check at `fold` is unsafe. The check alone
is sound, but refuses 17 correct mdtests and 3 examples, with no word to repair them.

More in `details.md`, written for an older version: the other holes and the measurements.
