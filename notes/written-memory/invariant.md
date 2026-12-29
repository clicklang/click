# When a clause may claim written bytes

**The rule.** A clause may claim that bytes are written only if both hold:

1. They were shown written where the claim was made.
2. Since then the state held the clause itself, or got it back from someone who had to show
   the bytes written to return it.

Only an owner can leave a byte unwritten, so a clause that stayed put stays true. Every hole
of this kind broke part 2: a clause was lent and came back with its old claim.

One exception ends every claim at once: a copy of bytes that may be unwritten. A state that
has made one trusts no clause.

## Where a claim is made

| Place | What shows the bytes written | Must refuse | Must accept |
|---|---|---|---|
| Function entry | every caller, clause by clause | `a_folded_guarded_box_cannot_lend_unwritten_bytes` | `a_folded_guarded_box_lends_its_written_part` |
| Call return, `memset` included | the callee's exit check | `an_element_unwritten_after_a_call_wrote_the_range_is_not_returned`, `a_partial_memset_does_not_write_the_whole_range` | `an_element_of_a_range_a_call_wrote_is_lent`, `memory_cleared_by_memset_is_read_as_an_int` |
| `memcpy`, `memmove` | the caller, for every source byte | `a_copy_of_part_of_an_int_array_does_not_write_all_of_it`, `memmove_carries_an_unwritten_byte_to_its_new_place` | `memcpy_from_written_bytes_leaves_its_destination_written`, `memmove_of_written_bytes_writes_what_it_reaches` |
| A memory clause with a proof name | as for the same clause without the name | `a_named_unwritten_segment_is_not_read_at_entry`, `a_named_segment_is_not_returned_unwritten` | `a_named_segment_is_returned_written_again` |
| `unfold` of one element of an iterated clause | whoever made the resource | `an_element_with_padding_is_not_written_whole` | `an_element_taken_from_an_iterated_clause_is_written` |
| `unfold` | whoever made the resource, below | `a_folded_uninitialized_clause_gives_no_read` | `a_struct_without_padding_is_folded_into_bytes` |
| Lock, thread join | the unlock or the worker's exit | `a_mutex_does_not_make_the_bytes_it_protects_written` | `a_local_a_worker_wrote_keeps_its_resource_facts` |
| Loop entry | the state before the loop | `a_loop_clause_does_not_make_unwritten_bytes_written` | `a_loop_body_returns_a_byte_it_wrote_again` |
| Loop head | the end of every pass | `a_loop_body_cannot_return_unwritten_bytes_to_its_head` | the same |
| Loop over a value of unknown size (a Rust type parameter) | the state before the loop, then the end of every pass | the second half of `charon_a_generic_option_is_lent_again_after_a_callee_wrote_it` | its first half |
| Loop that borrows a field of unknown size in C++ and writes several locals | the holder's clause, when it is written in full with no holes | the refused halves of the other generic-field tests | `cpp_a_loop_that_borrows_a_generic_field_may_write_several_locals` |
| Filling loop | its `defined` invariant | `a_loop_that_skips_its_store_cannot_claim_the_element` | `a_filling_loop_claims_the_elements_it_wrote` |
| Join, pieces put together | each arm, for the joined piece | `bytes_only_one_branch_arm_leaves_unwritten_are_unwritten_after_it` | `bytes_both_branch_arms_keep_written_are_written_after_it` |
| Two written pieces that meet | both claims | `memsets_that_leave_a_byte_do_not_write_the_whole_range` | `memsets_that_meet_at_any_byte_write_the_whole_range` |

## Who else could make a claim

I searched the code for every place that sets a claim, instead of listing them from memory. A
memory clause gets one in a single function (`evaluate_loop_effect_segment_with_facts`), and
only where its caller says the clause was already checked. There are 48 such callers, and they
take their clauses from three sources: a function's entry, what a call returns, and **the body
of a held resource**. The last one is only as good as whoever made the resource. Everything
below was tried with a false program, and with a true one where the last column names one.

| Who makes the resource | Asks for written bytes | True program |
|---|---|---|
| `fold`, with an arm of a `match`, a `field`, or an authority in the body | yes | yes |
| Closing a `with` | yes | yes |
| `create` of a member with fields | yes | yes |
| `create` of a member without fields, in the body, at entry or at exit | **no, found by lane 21**; now yes | yes |
| Giving one element back to an iterated clause | **not when another name left it unwritten**; now yes | yes |
| Forming a whole iterated clause | the same gap, same repair | yes |
| A call that puts a resource together from the caller's parts | yes | yes |
| A wrapper around a member (`held(p) { owns member(p); }`) | it holds no bytes itself; opening it records what the member says | yes. Master folds a wrapper over an `uninitialized(...)` member but cannot unfold it; fixed here |
| Unlocking a mutex | yes: it takes a folded resource | yes |
| `create` of an abstract resource | holds no memory | |

Other ways to come by memory that counts as written:

| Way | What I found |
|---|---|
| Library contracts | `memset`, C++ `memcpy`, C++ `span` and three in Rust hand back plain memory. The two copies ask for a written source. `snprintf`, `memmove` and C `memcpy` hand back `uninitialized(...)`. I read only the clauses of `span` and Rust |
| Starting a thread | the caller must show the worker's plain clauses written |
| A struct passed or returned by value | refused while a field is unwritten |
| C++ constructors | the C++ importer refuses one that does not set every field |
| A function used through a function type | an implementation that returns the bytes unwritten is refused; one that writes them again verifies |
| A named storage segment, and a mutex `init`, `lock`, `unlock` and `destroy` | small programs behave as they should: `destroy` hands the storage back with no claim |
| A resource at a composed type argument | small programs behave as they should |
| Rust iterator contracts | read only, not tested; I saw no claim without its source |
| Turning a view into ownership | I found no code that does it |
| Rust moves | not tested beyond the Rust test suite |

## Where a claim is kept

| Place | Why it is still true | Must refuse | Must accept |
|---|---|---|---|
| Part of a range is given away | the rest did not move | `an_element_unwritten_after_a_call_wrote_the_range_is_not_returned` | `an_element_of_a_range_a_call_wrote_is_lent` |
| Clauses beside a call | the call did not have them | `a_write_does_not_survive_a_call_that_takes_its_resource` | `a_written_local_lent_beside_a_folded_resource_stays_written` |
| A lent value of unknown size, beside memory the call does not name | the record covers the whole value, not a stand-in width | | `a_lent_value_of_unknown_size_stays_written_beside_an_unnamed_footprint` |
| Clauses around a loop | dropped for what the loop had, unless its exit shows the bytes written | `a_cell_a_loop_unwrites_beside_an_unwritten_one_is_not_read`, `a_cell_a_loop_unwrites_under_another_name_is_not_read`, `a_cell_an_inner_loop_unwrites_is_not_read_after_the_outer_one` | `a_cell_beside_the_ones_a_loop_unwrites_is_read`, `a_cell_a_loop_writes_again_is_read_after_it` |
| Join of equal arms | only what every arm claims | `a_cell_unwritten_before_two_equal_arms_is_not_read_after_them` | `a_cell_written_after_two_equal_arms_is_read`, `a_pass_whose_inner_arms_end_alike_goes_on` |
| Inside `with` | the resource stays held, but its body has the bytes, so the resource's views go | `a_with_body_that_unwrites_a_cell_does_not_read_it`, `a_memset_in_a_with_body_does_not_outlast_a_call_that_unwrites` | `a_with_body_that_writes_a_cell_again_closes` |
| Views read through a folded resource | they gain no claim, and go when it opens | `observing_a_viewed_box_does_not_make_it_written` | `a_folded_guarded_box_lends_its_written_part` |
| A clause restated under an equal name | the bytes are the same | `a_byte_index_one_past_the_written_ints_of_an_equal_pointer_is_not_read` | `a_byte_index_within_the_written_ints_of_an_equal_pointer_is_read` |

A search for the clauses beside a range looks at no more than eight under one base. When it
finds none, a claim is not made, or no claim counts any more. It never keeps one.

## Why arena's `defined(...)` failed the raise-lower audit

It was a real gap, now fixed. `unfold` stated the body's facts in the state from before the
unfold. That state holds the resource closed, so `defined(...)` written back through `at(...)`
met no clause for the bytes and did not lower to the same fact. `unfold` now states them in
the state that holds the open body.

## Could one place enforce it?

Yes, at the read: give each claim and each unwriting a time, and let a claim count only when
no later unwriting may overlap its bytes. I have not built it. It would cost:

- **Correct programs.** "May overlap" is decided from how addresses are written, so
  unwriting `q[0]` would end the claim on `p[0..n]` whenever nothing says `p` and `q` are
  apart. Today ownership says it.
- **The same work at joins and loop heads.** Times from two arms cannot be compared, so both
  would still have to show the bytes written again.
- **Size.** I estimate 300 to 500 lines, much of it replacing what is there.

So it would guard against a forgotten place, but not remove the list. I would not hold this
change for it.

**The mark that no clause is evidence** (`holds_copied_unwritten`) is part of a memory state's
identity: `a_state_that_distrusts_written_claims_is_not_the_one_that_trusts_them`.
