# Handover of the padding fix and row 520 (30 December 2026)

## Which commit is what

- `e8d9b4d77a`: the padding fix (rows 563, 524, 525, 532) on master
  `38910390d4`, no notes and no row 520. **This is the one to land.** It is
  reachable from this branch. It merged without conflicts with master
  `953374e019`; that merge was not built. Master has moved since.
- The merge that adds this file: row 520 and these notes over it. **Never
  compiled.** One conflict was resolved by hand, in
  `has_same_allocation_lifetimes_up_to_ended` (`src/kernel/primitives.rs`): a
  mark added on anything but static storage is accepted (row 520), and one on
  static storage where the pass shows the bytes written (#8291).

Row 520 is meant to land after the padding fix, as its own commit. Its code is
the diff of `src` and `mdtests` against `e8d9b4d77a`: three source files, three
mdtests. Its own checks passed on the older base `c0caa91929` or before, not here.
Leave `notes/` out of anything that lands.

## Checks finished on `e8d9b4d77a`

- Gate 11,652 of 11,652. Clippy and fmt clean. Four json-c integrations pass.
- Scaling tests of the nightly profile: 584 of 585. The failure,
  `mixed_width_owned_entry_work_is_independent_of_segment_length`, was on
  master before this work.
- Fact stability: 0 failing. Raise-lower: 18 failing, as many as on master
  `7a78282a13`, in the same places.
- Design files: the same verdict as `7a78282a13` for all 201 (28 fail on both).
- Work over 170 examples: +0.30% against `38910390d4`, at most +5.7%
  (`allocated-linked-list`).
- 13,805 wide random programs: no verdict differs from `7a78282a13`.
- Padding sets: no wrong program accepted. `7a78282a13` accepts 208 of the 363
  wrong ones first counted on `3bda509e27`, and 34 more in the two newest sets.
  Three correct programs that `7a78282a13` accepts are refused; see below.

Not run: the rest of the nightly suite.

## What the test programs covered

The generators and programs were not pushed, because master still accepts many
of the wrong ones. Each program clears or fills a struct with 4 bytes of padding
(a pointer and an `int`), lets something make the padding unwritten again, and
then reads one byte: 8 (a field), 12 (padding) or all of them through a call.
Varied were:

- where the struct is: a local, a heap block, a parameter, an array element
- what loses the padding: struct assignment, `memcpy`, a call that owns the
  struct, folding and unfolding
- where: before, inside or after a loop, on one arm of an `if`, before
  `break`, `continue` or `return`, in a nested loop, in a `switch` (falling
  through, no default, nested, a `break` inside an `if`)
- what writes it again: `memset`, byte stores, a call that returns it
  written, on every path or on one
- pointers set by an `if`, a `switch` or `?:` and then assigned through

## Correct programs refused

- Three programs with a loop that owns two structs and calls a function on one.
  Way round: leave the other out of `owns`. Documented, with an mdtest.
- A struct folded across the loop. Way round: keep it unfolded. Documented,
  with an mdtest.
- Bytes written again inside a C++ `try` do not count. No way round; read from
  the code, not shown by a program.
- `programs/handover/memcpy_in_a_loop_is_refused.md`: from #8291, not from this
  fix. The proof shows every field written and the loop is still refused.
  Assign the struct instead.

Separate, on master too, not filed:
`programs/handover/call_in_a_try_in_a_loop_is_refused.md` ends in an internal
error, on alignment. #8293 raised the work of
`rbtree_size_insert_context_double_rotation.click` by 11.5% (971,641 to
1,083,708), nearly all of it in one `loop` step.

## Notes for later merges

- Row 319: `with_returned_body_initialization` must call
  `with_folded_padding_unwritten` first. Keep both scaling tests.
- Row 432: in `restore_loop_exit_state` keep the preparation of `frame` and the
  exchanged facts. Return `state.with_resource_context(frame.into_owned())`
  where the state equals the body, and end with
  `restore_frame_after_exchange(body, &frame, assumptions)`.
- Row 440: in `resource_lowering.rs` keep both the `spec_definitions` and the
  `constructed` arguments.
- #7710 was not started. The candidate was `f32e451cf3` on
  `claude/soundness-14-private-merge`. `blocks_hidden_in_counts` is now
  `hidden_blocks_not_opened`. Keep both the refusal of a call given a named
  resource that hides a block and row 421's `open_allocations`.
- Not run: the random programs against `419bacf3fc`.
