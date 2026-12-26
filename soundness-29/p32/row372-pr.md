# Follow a freed pointer back to a cell the steps between kept

```text
Design check
- Part: symbolic execution, the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: for a pointer that is itself a read, one lookup keyed by the program point the read is
  named at, then one access query keyed by the cell; at most 4 steps back. A step is recorded
  only once something was freed, or while the function holds an allocation. Scaling test
  `a_read_is_followed_before_a_free_without_reading_the_other_frees_or_cells`, at 4, 32 and
  256 frees and other cells
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation: its value is indeterminate after the free`
```

## Problem

Follow-up to row 370. Under `requires a[i] == p`, `a[i]` was still usable after `free(p)`, and so
was a global holding `p`. Click names such a read at the free, so nothing tied it to the value
before. A store could do the same to a viewed field: `a[1] = r` made Click forget `b->p` when
another field of `b` was held too. Click then proved results that gcc at `-O2` does not give.

## Change

Each free, call and store, including a copy of a whole struct, now records the point before it, what was held across it, and the
bytes a store wrote. When the freed-pointer check meets a read named at such a point, it checks
the read of the same cell before that step, if the step left the cell alone.
146 lines added and 9 removed in nine kernel files.

## Still accepted, and gcc can give a wrong result

- A read of `a[i]` after a store into the same array, such as `a[0] = r`.
- A read more than 4 such steps after the block was freed or the cell last read.
- An owned cell read after a loop that neither declares its resources nor states the cell's
  value. With `invariant b->p == p` it is refused.
- A local that a loop leaves holding a freed pointer (row 377).

## What is lost

Nothing found. An independent attack run lost none of 1,650 correct programs (on `c19359d2b5`,
before struct copies were covered). Of 2,212 mdtests that mention `views`, `free` or `realloc`, only the new test
changes its result against row 370, and no other message changes.

## Checked

On `0f782164ac`, over row 370 on master 66dee714e9:

- Gate with Charon: 11,228 unit tests and 5 of 5 fixture suites pass. Clippy is clean.
- Audits on the 622 mdtests that use `free` or `realloc`: fact-stability 0 failing of 51,393;
  raise-lower 8 differences, at the same places as before.
- 80 programs that read a freed pointer from memory after a callee frees it: all refused.
- The comparison of 2,212 mdtests also ran on `c19359d2b5`.
- cJSON on `c19359d2b5`: 33 of 33 proofs pass, 60 fewer work units on 170 million.
- Not run: the nightly suite, the whole-repository audits and json-c.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
