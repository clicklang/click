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
- After the loop, the mark stays only if some pass, or the way in, left the pointer freed.
- A join of branches keeps the marks of each branch.

A local with no value at the loop head needs no mark: reading it is already refused as a read of
uninitialized storage, also through its address.

Reads in invariants, `owns` clauses and effect clauses count as reads. 509 lines added and 11
removed, 327 of the added ones in one new file. In loops with 2, 4 and 8 such locals the work grows
by less than 0.1%.

## What is lost

Correct programs where a pass leaves a pointer freed and the next pass never really uses it:

- its address is taken, and the block is freed through another pointer (`*slot = m; ... free(m);`);
- the next pass reads it only under a flag that makes the read harmless;
- the next pass only copies it.

Setting the pointer to 0 after the free keeps the program valid.

## Still accepted, and a compiler can give a wrong result

- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract doesn't say so.
- A pointer to a list's first node, used after a call or loop has freed the list.

## Checked

On master 38480096d4 with 8f22891d8f and row 372:

- `scripts/check.sh` passes: 11,281 tests, then 5 more, including all mdtests.
- Clippy finds only the 10 problems that base already had, since fixed on master.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 52,731 checks.
  Raise-lower lists 8 facts that come back in another form, as many as before.
- Not run: the nightly suite, cJSON and json-c.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
