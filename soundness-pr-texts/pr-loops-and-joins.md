# Look back past loops and joins for a stored new block

#8127 refuses to compare a pointer read from memory that may hold a new block's
pointer. To show that a cell holds none, Click looks back through the last 16
memory steps, but the search stopped at every loop and at joins of branches. So
this correct code was refused, though no step puts a new block's pointer in
`b->q`:

```c
int *m = make(); b->p = m; b->q = r;
int i = 0;
while (i < 1) { free(m); b->p = 0; i = i + 1; }
return b->q == r;
```

## Change

- The search passes a loop when no loop so far may have stored a pointer other
  than null while a new block existed. Storing one byte or eight counts, since
  that can copy a pointer; so does calling any function.
- At a join it follows each arm, within the same 16 steps in all.
- Past a loop or a join, a pointer stored in the cell must be known to be older
  than every new block: null, passed in, read as it was at entry, or to storage
  that isn't allocated. An unknown one, such as a local an `if` may have
  assigned, is refused, and so is a byte written to the cell.

What else a loop is taken to hide doesn't change, so this only adds
acceptances.

The loop's recorded write footprint can't answer this: in the program above it
is all of `*b`.

## Known limits

- The search still ends at a call, and at a loop that stores a pointer or calls
  a function.
- A local whose address is taken has an unknown value inside and after such a
  loop, even if the loop never writes it. An invariant such as `l == 0` states
  it. Five of the 13 programs known to be lost to #8127 are of this kind and
  verify with that invariant. The other eight verify again as written.
- A plain local that a loop or an `if` may have made new is still compared as if
  it were older. That was so before this change and is being fixed separately.

## Tests

- `mdtests/a_field_is_compared_after_a_loop_that_clears_another.md`
- `mdtests/a_new_block_a_loop_moved_is_not_compared_with_a_stale_pointer.md`
- `mdtests/a_new_block_a_loop_copied_by_bytes_is_not_compared_with_a_stale_pointer.md`
- `mdtests/a_pointer_an_if_may_have_made_new_is_not_compared_after_a_loop.md`
- `looking_back_over_loops_and_joins_is_bounded`: 2, 32 and 128 loops, and 32
  and 128 joins.

The full local gate (11,416 + 5 tests) and Clippy passed before the latest merge with master. The nightly suite wasn't run.

```text
Design check
- Part: undefined-behavior check of a pointer comparison (fast)
- Why this part: every such comparison needs it, and it is a refusal
- Fast: the recorded steps before the read, at most 16 in all; one lookup of the
  cell per step; two marker lookups in memory, set when the loop's body is
  visited as before. looking_back_over_loops_and_joins_is_bounded
- Slow: nothing
- Fact-stable: facts only show a store apart from the cell; no term changes
- Failure: "comparison of a new allocation with a pointer that is not shown to
  point to a live object"
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
