# Working notes: resources that say which bytes are written

Not for merging. The change ends at b08b4506b8, on master 9e5555f7cd. It is the second parent of
the tip of `claude/soundness-13-folded-initialization`; never merge that tip itself, whose history
holds another pull request's commits. The change waits for the user to accept the rule.

`decision.md` and `invariant.md` describe 55a0689017. The other files here are older.

- `short.md`: the short page to decide from.
- `decision.md`: the long version.
- `pr.md`: the pull request text.
- `invariant.md`: the rule for claiming written bytes, and every place that makes or keeps the
  claim, with its tests.
- `details.md`: more behind the decision, including every checked-in proof that changes.
- `summary.md`: older notes at f96efae240, measurements, and correct programs still refused.
- `programs/`: the test programs, with the verdicts of three builds.
  `verdicts-f96efae240.tsv` has the newest: 0 is verified, 1 is refused. `struct-loan/` has
  the programs for bytes lent as a struct with padding, `generic-values/` those for generic C++ objects,
  and `memset-memcpy/` those for the two calls, with their own `verdicts-memset-memcpy.tsv`.

At f96efae240 the branch was merged with master 7cd2653e01. It is not merged with lane 5 or #7710; a trial
merge of c46056026d with both was made and passed.

## Merging with master

The points below are from earlier merges.

- `rewrite_resource_instance_selecting_children_unspelled` in `functions.rs` merges
  without a conflict and is wrong. `opened_body_padding(state, ...)` must take `&next`,
  or an unfold loses the unwritten marks it just made. The mdtest
  `a_nested_instance_keeps_its_unwritten_field_when_opened.md` catches it. The
  `observe` route above it has the same call and needs the same change.
- `memory_range_is_initialized` takes a new `padding` argument. The iterated clause
  passes its own; `new_marks_touch_only_folded_memory` passes `None`.
- In the other hunks both sides are kept, except: `iterated.rs` keeps `opened`,
  `naming_resource_cells` assigns `next`, and `RESOURCE_SEMANTICS_VERSION` stays removed.
- `check_range_initialization` is split on master. This branch's test that a clause
  supplied the range without a value belongs in `may_hold_unwritten_storage`; the
  compiler warns about dead code in `Lender` when it is left out.
- Two C++ mdtest captures must be exported again for master's newer exporter.

## Proposed order

Each size is an estimate; none of the pieces has been built alone.

0. Lane 5 (3a0006b256), #7959, #7710, in any order.
1. Written claims on plain contract and loop clauses, about 500 lines.
2. The rule: the word in bodies, the check at `fold`, and marks through unfold,
   call, return, throw, loops, threads and mutexes, about 2,100 lines. Loops,
   threads and mutexes cannot be left for later: old evidence would survive a
   resource that comes back unwritten.
3. The word in iterated clauses, about 65 lines.

If 1 does not stand alone, 1 and 2 are one change.

## Checked on the trial merge

Full fast suite: every mdtest and unit test passes except the `rust_import` tests,
whose front end is not installed, and one raise-lower test that 5eded74e99 fixes and
that was rerun alone. All programs under `programs/` have the expected verdict. All
examples verify. Not run: nightly, Rust, timings. Not covered: refolding one of several resources with
equal arguments whose body directly owns the hidden pointer's bytes.

Lane 5's test `a_range_filled_under_another_name_is_written.md` failed at first: a
returned range that keeps its consumed representation also kept the mark that it came
from an `uninitialized(...)` clause. Fixed on the branch in f429e83e1d.

## Fixed: a guard settled after entry

Unwritten bytes under such a guard were read or lent as written until 3871d01981: see
`programs/README.md`.
No Rust program tests it.

## Still to check

- Lane 5's `without_uninitialized_object` and `is_empty` duplicate
  `forget_uninitialized_object` and `is_empty_under` here, and
  `bounded_range_is_initialized` may overlap `range_is_written_as_owned`. The trial
  merge keeps both.
- `programs/raise-lower/u6.click`: unfolding a resource whose body says
  `fact defined(*p)` publishes the fact about the memory before the unfold names the
  cell, so it does not read back to the same term. Master does the same.

## Fixed: a guarded clause taken for the written one

Up to 5eded74e99 a held `forall k { if g { owns uninitialized(d[k..k+1]); } }` served as
the same clause without the word, and a closed program proved a false result. Found by
lane 27, fixed in c46056026d. The other places that compare, key or rebuild a clause
were read for the same omission; none has it. The trial merge includes the fix. The full
suite was not rerun on that merge, only its initialization and resource tests.
