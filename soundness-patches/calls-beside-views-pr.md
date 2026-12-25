Title: Keep the cost of a call in step with the number of pointer parameters

A call beside many `views` clauses gets much cheaper to verify. The cost used to grow faster than the number of pointer parameters; now it grows in step with it.

```c
struct s { int a; int b; };
void f(struct s *p0, ..., struct s *pN, struct s *z) { fill(z); }
```
with `requires z == p0; owns p0[0..1]; views p1[0..1]; ... views pN[0..1];`

Work units ("before" is master 7f452cd57c, which already has #7985):

| Pointer parameters | 8 | 16 | 32 | 64 |
|---|---|---|---|---|
| One call, before | 5,520 | 14,080 | 42,720 | 146,080 |
| One call, after | 4,926 | 9,006 | 17,166 | 33,486 |
| Six calls, before | 23,281 | 64,249 | 215,305 | 793,897 |
| Six calls, after | 17,967 | 31,095 | 57,351 | 109,863 |

It costs a little more where there is nothing to gain: one call beside 64 owned structs goes from 1,349 to 1,526 units.

Design check
- Part: checking a call, deciding which known values survive it (fast)
- Why this part: every call asks this about every cell it might write
- Fast: `anchored_memory_separation_candidates`, keyed by the pair of addresses (the written range, or its one exact alias; the cell, or the object that holds it). At most four lookups per cell. Scaling test `asking_a_parameters_field_against_a_written_parameter_reads_one_separation`: 108 units (179 under another name) at 8, 32 and 128 separations. The same end to end is nightly, `a_call_beside_views_is_linear_in_them`
- Slow: not touched. Expanded proofs need no new syntax
- Fact-stable: no lowering is touched, and the fact-stability audit gives identical records on master and here
- Failure: a miss goes on to the old lookup, so messages don't change

## Cause

For each cell, a call asks whether a stated separation keeps it apart from what the call writes. Those facts are looked up by memory block (by pair of blocks since #7985), and all of a function's parameters share one block, so each cell walked every fact. For a struct's later fields the walk also found nothing: the check asked for a whole 4-byte element at the field's address, and the stated range is counted in structs.

## Fix

Look the fact up by the pair of addresses first, and check by bytes that the field lies inside the stated range. When the written pointer is used under another name, the proof records the equality as well as the separation. No new kind of fact is accepted: the separation must already be stated.

One effect goes beyond speed: a field that was missed before is now known to survive the call, so its value is kept. No program tried so far changes its verdict because of this.

## Checked

On the merge with master 7f452cd57c:
- `scripts/check.sh`: 11,155 unit tests and 5 fixture tests pass, the Rust import suite included.
- Clippy: no errors.
- 115 small programs in which a call does or doesn't write the field that is read. None of the 69 false ones is accepted, and every verdict matches master. The 40 that verify also expand, and the expanded proofs verify.

On the same lookup before that merge (53ef493ddc, on master 7cd2653e0):
- A second, independently written set of 4,292 programs (4,000 random, 292 by hand: folded resources, a mutex, nested structs, pointers changed after the separation was stated). None of its 1,725 false ones is accepted, and every verdict matches master.
- The cJSON proofs: all 33 files pass, with 0.005% more work.
- Audits, over 421 of the mdtests: fact-stability 0 failing of 23,258, raise-lower 88 failing of 5,080, the same on both sides.

Not run: the nightly suite, the audits over the whole corpus, and master's commits after 7f452cd57c. Generic C++ and Rust code wasn't attacked. Variable indices (`p + i` written, `p[j]` read) aren't really tested by my programs, because the correct versions are refused as well, before and after.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LNUtoB9NnVu7s3e5U
