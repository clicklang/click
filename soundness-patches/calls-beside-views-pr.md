Title: Keep the cost of a call in step with the number of pointer parameters

A call beside many `views` clauses gets much cheaper to verify. The cost used to grow faster than the number of pointer parameters; now it grows in step with it.

```c
struct s { int a; int b; };
void f(struct s *p0, ..., struct s *pN, struct s *z) { fill(z); }
```
with `requires z == p0; owns p0[0..1]; views p1[0..1]; ... views pN[0..1];`

Work units ("before" is master 86c7faf888):

| Pointer parameters | 8 | 16 | 32 | 64 |
|---|---|---|---|---|
| One call, before | 4,922 | 12,850 | 40,226 | 141,058 |
| One call, after | 4,496 | 8,136 | 15,416 | 29,976 |
| Six calls, before | 21,833 | 61,209 | 209,081 | 781,305 |
| Six calls, after | 17,527 | 30,215 | 55,591 | 106,343 |

It costs a little more where there is nothing to gain: one call beside 64 owned structs goes from 1,304 to 1,481 units.

Design check
- Part: checking a call, deciding which known values survive it (fast)
- Why this part: every call asks this about every cell it might write
- Fast: `anchored_memory_separation_candidates`, keyed by the pair of addresses (the written range, or its one exact alias; the cell, or the object that holds it). At most four lookups per cell. Scaling test `a_call_beside_views_is_linear_in_them`, 8, 16 and 32 views, with and without an alias
- Slow: not touched. Expanded proofs need no new syntax
- Fact-stable: no lowering is touched, and the fact-stability audit gives identical records on master and here
- Failure: a miss goes on to the old lookup, so messages don't change

## Cause

For each cell, a call asks whether a stated separation keeps it apart from what the call writes. Those facts were looked up by memory block, and all of a function's parameters share one block, so each cell walked every fact. For a struct's later fields the walk also found nothing: the check asked for a whole 4-byte element at the field's address, and the stated range is counted in structs.

## Fix

Look the fact up by the pair of addresses first, and check by bytes that the field lies inside the stated range. When the written pointer is used under another name, the proof records the equality as well as the separation. No new kind of fact is accepted: the separation must already be stated.

One effect goes beyond speed: a field that was missed before is now known to survive the call, so its value is kept. No program tried so far changes its verdict because of this.

## Checked

- `scripts/check.sh`: 11,040 unit tests and 5 fixture tests pass. That run had no Charon and skipped the Rust import suite; run separately on the same commit, its 82 tests pass.
- 115 small programs in which a call does or doesn't write the field that is read. None of the 69 false ones is accepted, and every verdict matches master 86c7faf888. The 40 that verify also expand, and the expanded proofs verify.
- A second, independently written set of 4,292 programs (4,000 random, 292 by hand: folded resources, a mutex, nested structs, pointers changed after the separation was stated). None of its 1,725 false ones is accepted, and every verdict matches master 86c7faf888.
- Clippy: the same five errors as master.
- Audits, over 421 of the mdtests, here and on the base 7cd2653e0: fact-stability 0 failing of 23,258 on both; raise-lower 88 failing of 5,080 on both, the same 88. Nine of the 421 don't verify in that folder, on either: three lack an imported file and six belong to another change that isn't in master.

Not run: the nightly suite and the audits over the whole corpus. Generic C++ and Rust code wasn't attacked. Variable indices (`p + i` written, `p[j]` read) aren't really tested by my programs, because the correct versions are refused as well, before and after.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LNUtoB9NnVu7s3e5U
