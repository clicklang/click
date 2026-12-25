# Design: one record for a range of parameter memory a call drops

For `LANE5_SLOW_RANGE_BESIDE_UNWRITTEN.md`. Nothing is built. Read at 8fafa18727;
the code concerned is the same on master.

Design check
- Part: the record of which bytes are initialized, kept by a memory transition (fast)
- Why this part: every call that drops cached values must keep that they were written
- Fast: recording is one predecessor lookup, plus the records it merges, each of
  which it removes. A covering query is the exact lookup of today, then one
  predecessor lookup. Key: the pointer's symbolic part, then its constant part.
  Scaling test: calls that take 16, 1,024 and 2^20 elements beside an unwritten
  buffer, and a load of one element beside 16 to 1,024 unrelated ranges
- Slow: none
- Fact-stable: no fact is read
- Failure: a missed lookup refuses, with the existing "read of uninitialized storage"

## Cause

`InitializedBytes` already keeps a fully written array as one entry, but only at
constant offsets. Every pointer parameter has a symbolic offset, `p + c`, and there
an entry covers only a read at that exact spelling. So
`record_dropped_initialized_run_slots` records a dropped range one element at a
time: 2^20 inserts for `touch(p, 1048576)`.

## Change

Split an offset into its symbolic part and its constant (`offset_stem_and_constant`,
which `forget_in_object` already uses), and keep the entries of one symbolic part as
runs, as for constants: disjoint, non-adjacent, merged when recorded.

1. `record`, `covers`, `run_at_or_before`: work on (symbolic part, constant).
2. `record_dropped_initialized_run_slots`: record a contiguous range once.
3. `forget`: cut a run, where today it removes one exact spelling.
4. `intersection`, at joins: clip runs with the same symbolic part.

`p` itself has no constant part and sorts apart from `p + c`, so a run that starts
at `p` needs its own exact lookup. This is one more lookup, not a scan.

Offsets with an index in them, such as `p[i]`, stay as they are.

## What could go wrong

- **Forgetting too little is unsound.** Today a symbolic entry is one access wide, so
  removing the exact spelling is enough. A run holds many addresses, so every place
  that forgets has to cut it: `forget`, `forget_in_object` (already does),
  `copy_exact_range_from`, `forget_symbolic_offsets` and `retain_candidates`. The last
  two decide by the entry's start and must drop the whole run if any of it may be
  concerned.
- **Substitution** can turn two symbolic parts into one. `map_pointers` already
  records every entry afresh, so runs merge there without a change.
- **Padding** visits a block's symbolic entries one by one
  (`indexed_runs`, `object_padding.rs`). A run is one wider entry there, and a cut
  must leave the rest of it.
- Two spellings of one address (`p + 4` and `q + 4` with `q == p`) are no more equal
  than today.

## Size, estimated

- about 90 lines added and 30 removed in `initialized_bytes.rs`, about 15 in
  `memory_state.rs`, and perhaps 10 in `object_padding.rs`
- unit tests for record, cut, join and substitution of runs
- 1 scaling test
- 3 mdtests: the slow program; an element read back after the call; one wiped element
  that must stay unwritten

Risk is moderate: the record answers "was this byte written", so it needs the same
random attack sets as the main fix.

A smaller first step is possible: when a call drops a contiguous range, record it as
one wide entry at its start, and let `covers` look one entry back. It needs the same
care in `forget`, and saves only the merging, so I don't recommend it.
