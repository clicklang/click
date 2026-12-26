# Refuse a local that a loop pass may have left freed

```text
Design check
- Part: symbolic execution, loop heads and exits, and the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: one walk over the loop body finds the pointers each pass assigns before reading; a use
  is one lookup keyed by the pointer's block. Scaling test
  `finding_overwritten_locals_is_linear_in_the_body`, at 16, 64 and 256 statements
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`, or `the next pass of the loop may read
  the local `z`, which this pass leaves pointing into a freed allocation`
```

## Problem

Follow-up to row 372. A loop gives each local it assigns an unknown value at its head and exit.
If a pass left `z` pointing into a block it had freed, nothing remembered that, so `z` was usable
in the next pass and after the loop. Click then proved results that compilers do not give.

## Change

- At the loop head, a pointer that every pass assigns before reading is marked as possibly freed.
- Any other pointer the loop assigns may not end a pass freed.
- After the loop, the mark stays only if some pass, or the way in, left the pointer freed.

Reads in invariants, `owns` clauses and effect clauses count as reads. 390 lines added and 8
removed, 241 of them in one new file; 19 of these lines carry the mark through copied states.

## Still accepted, and a compiler can give a wrong result

- `z = p` inside the loop and `free(p)` after it. This needs the loop to record which outside
  blocks a pass left `z` pointing at: roughly 60 to 80 more lines. Blocks that differ in each
  pass, such as `z = a[i]` and then `free(a[0])`, would stay open even then.
- A pointer to a list's first node, used after a call or loop has freed the list (row 380).

## What is lost

Nothing found. The usual loops that free a list, in four forms, still verify. Of 2,543 mdtests
with a loop, one correct program was refused by an earlier version and verifies now.

## Checked

- Gate with Charon on `5633f9662f`: 11,229 unit tests and 5 of 5 fixture suites pass. This head
  differs from it by one `&` that Clippy asked for. Clippy is clean here.
- Audits on the 626 mdtests that use `free` or `realloc`: fact-stability 0 failing of 51,594;
  raise-lower 8 differences, the same number as before.
- Not run: the nightly suite, the whole-repository audits, cJSON and json-c.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
