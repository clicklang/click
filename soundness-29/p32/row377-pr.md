# Refuse a local that a loop pass may have left freed

```text
Design check
- Part: symbolic execution, loop heads and exits, and the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: two walks over the loop body find the pointers a pass may leave freed; a use is one lookup
  keyed by the pointer's block. Scaling test `finding_overwritten_locals_is_linear_in_the_body`, at
  16, 64 and 256 locals
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`, or `the next pass of the loop may read
  the local `z`, which this pass leaves pointing into a freed allocation`
```

## Problem

A loop gives each local it assigns an unknown value at its head and exit. If a pass left `z`
pointing into a block it had freed, nothing remembered that, so `z` was usable in the next pass and
after the loop. Click then proved results that compilers don't give.

## Change

- At the loop head, a pointer is marked as possibly freed if every pass assigns it before reading
  it, or if its address is taken and some path through the pass ends by freeing it.
- Any other pointer the loop assigns may not end a pass freed.
- After the loop, the mark stays only if some pass, or the way in, left the pointer freed. A pass
  that ends with the value it started with doesn't count, also when it went through an inner loop:
  each mark records which loop heads it depends on.
- A join of branches keeps the marks of each branch.

A local with no value at the loop head needs no mark: reading it is already refused as a read of
uninitialized storage, also through its address.

Reads in invariants, `owns` clauses and effect clauses count as reads. 652 lines added and 14
removed, 455 of the added ones in one new file. The work grows by
less than 0.2% in most loops tried, and by at most 2.4%, for 32 pointers set in the innermost of
three nested loops.

## What is lost

Correct programs where a pass leaves a pointer freed and the next pass never really uses it:

- its address is taken, and the block is freed through another pointer (`*slot = m; ... free(m);`);
- the next pass reads it only under a flag or in a branch that never runs, or only the last pass
  frees it;
- a later loop resets it, since that loop may run no pass;
- the next pass only copies it.

Setting the pointer to 0 after the free keeps the program valid.

Among random loop programs that are correct and accepted before the change, 240 of 2,729 are lost, 189
of them in programs that take a local's address.

## Still accepted, and a compiler can give a wrong result

- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, or a global that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract doesn't say so.
- A pointer to a list's first node, used after a call or loop has freed the list.

## Checked

On master 01aaeb6bb9:

- `scripts/check.sh` passes: 11,317 tests, then 5 more, including all mdtests. Clippy is clean.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 53,088 checks.
  Raise-lower lists 9 facts, as before the change.

On the same change before that master was merged in:

- 4,000 random programs with loops nested up to three deep: 0 of 1,088 false ones accepted, where 695
  were before.
- All 33 cJSON and all 16 json-c proofs pass, together with a fix for a break on master at the time.

Not run: the nightly suite, rbtree and Bitcoin on this version. An earlier one had no new failures
there.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
