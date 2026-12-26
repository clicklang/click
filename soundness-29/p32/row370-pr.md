# Keep viewed cells across a free

```text
Design check
- Part: symbolic execution, the `free` step (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior, and only
  this step knows which cells the freed block cannot hold
- Fast: for each recorded cell the free already visits, one lookup in the access index of the
  remaining resources, keyed by the cell's address and width. Scaling test
  `a_free_finds_the_view_of_a_cached_cell_without_reading_the_others`, beside 4, 64 and 1,024
  other views
- Slow: none
- Fact-stable: facts only select the entry holding the cell; the term read is unchanged and
  the equality is a side fact
- Failure: `use of a pointer into a freed allocation: its value is indeterminate after the
  free`, naming the operation
```

## Problem

Follow-up to #7994. Under `requires b->p == p`, `b->p` was still usable after `free(p)` when the
function only views `b->p`. The free forgot viewed cells, so the read gave an unknown pointer.
With a later `malloc`, Click proved a result that gcc at `-O2` does not give.

## Change

`free` already carries the cells a function owns across it. It now carries viewed cells too.
Every remaining view has been refused or proven separate from the block by then, so there is no
new check. 47 lines added and 26 removed in two kernel files.

A store had a matching gap: with two fields of `b` held, `a[1] = r` made Click forget a viewed
`b->p`, because the lookup under `b` considered only owned fields when there was more than one.
It now considers a borrowed view next, by one more keyed lookup.

Correct proofs that read a viewed cell before and after an unrelated free now verify.

## Still accepted, and gcc gives a wrong result

- A pointer read from a cell at a symbolic index, `a[i]`
  (`attacks/row-372/symbolic_index.md`).
- A pointer read from a global (`attacks/row-372/global.md`).
- A pointer read from an owned cell after a loop whose invariants do not state its value
  (`attacks/row-372/owned_after_loop.md`). With `invariant b->p == p` it is refused.

## What is lost

One pattern. With `views b->p` and `requires b->p == p`,

```c
free(r);
if (b->p == 0) { }
free(p);
```

is now refused with `live allocation obligation was neither returned nor freed`. The way round is
`requires p != 0`. Master already refuses `if (p == 0) { } free(p);` this way, and this program
when `b->p` is owned: in the null branch `free(p)` frees nothing. Click used to accept the viewed
form only because it had forgotten that `b->p` was `p`.

## Cost

On programs with 1 to 16 viewed cells and 1 to 8 frees: 0.4% to 3.2% more work units, with the
same growth as before.

## Checked

- 661 mdtests and examples that mention `free` or `realloc`: identical output before and after,
  except the four new tests.
- About 190 attack programs: overlapping views, frees inside calls, cells changed after the
  free, loops, unions and byte views. No false result accepted beyond the gaps above.
- Gate with Charon: 11,183 unit tests and 5 of 5 fixture suites pass. Clippy is clean.
- Fact-stability audit on the mdtests that use `free` or `realloc`: 0 failing of 49,760.
  Raise-lower audit on the same files: 8 differences, the same 8 as master.
- The base is `7e436fe65f`, the repaired #7994 on master 0395733bd6.
- Not run: the nightly suite, the whole-repository audits, and cJSON and json-c.

The three programs named above are on the branch `claude/soundness-29-c-against-compilers`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
