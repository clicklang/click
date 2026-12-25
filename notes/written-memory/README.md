# Working notes: resources that say which bytes are written

Not for merging. The implementation is on `claude/soundness-13-folded-initialization`,
head 3871d01981, based on master f2cd06594b. It waits for the user to accept the rule.

- `summary.md`: the decision, measurements, and correct programs still refused.
- `programs/`: the test programs, with the verdicts of three builds.
- `merge-7710.patch`: a trial merge of c319612c11 into #7710 at bd417b2d9b.
  Apply with `git checkout bd417b2d9b && git apply --index merge-7710.patch`.

## Merging with master

- `rewrite_resource_instance_selecting_children_unspelled` in `functions.rs` merges
  without a conflict and is wrong. `opened_body_padding(state, ...)` must take `&next`,
  or an unfold loses the unwritten marks it just made. The mdtest
  `a_nested_instance_keeps_its_unwritten_field_when_opened.md` catches it.
- `memory_range_is_initialized` takes a new `padding` argument. The iterated clause
  passes its own; `new_marks_touch_only_folded_memory` passes `None`.
- In the other hunks both sides are kept, except: `iterated.rs` keeps `opened`,
  `naming_resource_cells` assigns `next`, and the higher semantics version stays.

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

## Checked on the trial merge with #7710

The fold check uses the pointer the fold chose: from a stored word, from the last
opening, and for two resources with equal arguments. 153 mdtests give the expected
verdict. Not run: the full suite, unit tests, examples, timings. Not covered:
refolding one of several resources with equal arguments whose body directly owns
the hidden pointer's bytes.

## Fixed: a guard settled after entry

Unwritten bytes under such a guard were read or lent as written until 3871d01981: see
`programs/README.md`. The trial merges above are older than the fix. No Rust program tests it.

## Still to check

- Lane 5, once landed: it records what was held when a clause left memory unwritten,
  and the marks an opened body adds make no such record. Its
  `without_uninitialized_object` and `is_empty` duplicate `forget_uninitialized_object`
  and `is_empty_under` here; `bounded_range_is_initialized` may overlap
  `range_is_written_as_owned`. This branch still accepts 15 of the programs lane 5
  refuses, as master does.
- #7959, once landed: it removes `RESOURCE_SEMANTICS_VERSION`, and its loop check for
  padding stands beside this branch's loop check for marks.
