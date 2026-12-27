# Follow a freed pointer back to a cell the steps between kept

```text
Design check
- Part: symbolic execution, the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: for a pointer that is itself a read, one lookup keyed by the program point the read is
  named at, then one access query keyed by the cell, reused while the same entry holds it; at
  most 4 steps back. A step is recorded only once something was freed, or while the function
  holds an allocation. Scaling tests:
  `a_read_is_followed_before_a_free_without_reading_the_other_frees_or_cells`, at 4, 32 and 256
  frees and other cells, and
  `a_read_at_an_index_after_a_free_costs_about_what_it_costs_before_one`, at 4, 8 and 16 rounds
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation: its value is indeterminate after the free`
```

## Problem

Under `requires a[i] == p`, `a[i]` was still usable after `free(p)`, and so was a global holding
`p`. Click names such a read at the free, so nothing tied it to the value before. A store could do
the same to a viewed field: `a[1] = r` made Click forget `b->p` when another field of `b` was held
too. Click then proved results that gcc at `-O2` doesn't give.

## Change

Each free, call and store, including a copy of a whole struct, now records the point before it,
what was held across it, and the bytes a store wrote. When the freed-pointer check meets a read
named at such a point, it checks the read of the same cell before that step, if the step left the
cell alone. 166 lines added and 18 removed in nine kernel files.

## Cost

In work units, for rounds of a read `a[i] == q` after a free:

| | before | after | |
|---|---|---|---|
| a call between reads, 64 rounds | 347,646 | 356,990 | +3% |
| a store between reads, 16 rounds | 18,832 | 28,892 | +53% |
| a store between reads, 64 rounds | 70,900 | 112,832 | +59% |
| 64 frees in a row, no such read | 686,112 | 686,112 | none |

"Before" is master fb810a79b5. An earlier version doubled the cost of many frees in a row; the test
`a_free_finds_the_owner_of_a_kept_cell_without_a_view_search`, at 16, 32, 64 and 128 held cells,
keeps that from coming back. On an earlier base, cJSON passed 33
of 33 proofs with 102 more units in 168.9 million, and no project moved by 1%.

## Still accepted, and gcc can give a wrong result

- A read of `a[i]` after a store into the same array, such as `a[0] = r`.
- A read more than 4 such steps after the block was freed or the cell last read.
- An owned cell read after a loop that neither declares its resources nor states the cell's
  value. With `invariant b->p == p` it is refused.
- A local that a loop leaves holding a freed pointer.

## What is lost

No correct program known. An independent run lost none of 1,650 correct random programs; that was
an earlier version, before struct copies were covered.

## Checked

On master fb810a79b5:

- `scripts/check.sh` passes: 11,301 tests, then 5 more, including all mdtests. Clippy is clean.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 52,301 checks.
  Raise-lower lists 8 facts that come back in another form, as many as without this change.
- Programs that use a pointer read again after a comparison found it equal to a freed one: all 20
  false ones are refused, where 12 were before, and no correct one is lost.
- Not run on this head: the nightly suite and cJSON.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
