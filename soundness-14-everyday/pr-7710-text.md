```text
Design check
- Part: resource bookkeeping, and binding the witnesses of a resource body (fast)
- Why this part: every fold, unfold and contract entry has to name the pointer a body binds
- Fast: the held instance is found by its identity, or as the last entry of the exact-fact index;
  clauses equal to each other resume from the last entry taken. Names are read from maps at the
  current path point. Scaling tests: `equal_instances_that_hide_pointers_are_linear_in_the_instances`,
  `opening_equal_children_that_hide_pointers_is_linear_in_the_children`,
  `reopening_a_witness_resource_across_calls_is_linear_in_the_calls` (each 4, 8, 16, 32),
  `opening_a_witness_resource_does_not_walk_the_path_since_it_closed` (4, 16, 64 stores)
  `freeing_a_block_lent_beside_others_is_linear_in_the_calls` (1, 2, 4, 8 calls lending 4 resources),
  `freeing_blocks_lent_together_does_not_search_their_calls_again` (2 and 8 calls),
  `freeing_a_block_kept_in_an_arm_is_linear_in_the_branches` (2, 4, 8, 16)
  The resources that hide a pointer are read from the source once per file. A resource proposition
  looks its resource's name up in that set.
- Slow: nothing added
- Fact-stable: `scripts/audit.sh fact-stability` has no failing line.
- Failure: a claim that two instances bind the same pointer fails as an ordinary unproved equality. A
  resource proposition about one says ``a resource proposition cannot name `r`, which hides a pointer``
```

Two resources with equal arguments were taken to hide the same pointer, so `click verify` accepted
false claims. Each held resource that hides a pointer is now its own instance, with its own pointer.

## The false claim

A resource body can bind a pointer: `let q: int32* where ...; owns cell(q);`. Its reader sees the
resource's arguments and not the pointer. Click named that pointer by the arguments. So two resources
with equal arguments, or one resource before and after it was folded again, were taken to hide the
same pointer. In `a_witness_is_new_after_a_call_that_returns_the_resource_rejected` master proves that
`g` returns 5, and the compiled program returns 7. In
`a_resource_folded_again_hides_its_new_pointer_rejected` it proves that a function which returns 1
returns 7. `two_instances_received_with_equal_arguments_hide_different_pointers_rejected` is the
shortest case. The leak that the same naming hid is already refused since #8019.

## The rule

- Each held resource that binds a pointer, itself or through a resource it owns, is its own
  instance. Folding makes an instance and records its pointer; unfolding reads the pointer of the
  instance it opens.
- An instance received from outside has an unknown pointer, different from every other name.
- An instance folded inside another that has no `field` keeps its identity.
- Two of them never merge into a count. `unfold(r(0))` opens the last one folded or received, and
  `consumes s: r(0); consumes t: r(0);` lets a proof choose.
- `unfold(r(0))` of `n of r(0)` takes out one unit, with a new pointer. Before, it took all of
  them, for every resource.
- The names are also renewed after a call that transfers a resource with a body, a lock, a join, a
  loop that owns a resource with a body or has no `owns` clause, a branch that folded, and a `with` block.
- A call or loop that takes only memory or abstract resources leaves a resource outside it as it was,
  with its pointer.
- A call that consumes such a resource can free the block it hides. The free is recorded under the
  pointer the caller knows, where the body gives one, and otherwise under the hidden name together
  with what the body says about it.
- When one contract refines another, equal resources of the two hide the same memory.
- A fold closes the body with the pointer its opening showed, also under another name or none.

## `separate`, `contains` and `viewable`

These propositions can no longer name a resource that hides a pointer, or one that owns or views
such a resource, by its arguments or by an instance name. Neither says what the resource covers. A
fact about it stayed after a refold around another pointer, and with separate instances that proved
a function returning 1 returns 7, also with two equal resources held at once, across a call or loop,
and through a predicate or theorem. A stale `contains` proves the same on master.

The rule holds in proofs, contracts, loop invariants, predicates, theorems and body facts. To state
such a fact, open the resource and name what it holds:
`let { q: x } = unfold(holds(0)); have separate(cell(x), memory(*b))`.

Two checked-in proofs stated one and lose four lines each, with no other change:
`examples/marked-linked-list` and `mdtests/c_decreases_resource_witness_child.md`.

Opening or observing such a resource, and calling a function that receives one, recorded a
`contains` fact about it. No proof could write that fact any more, so expansion could not state it.
Those three steps no longer record it (`containment_can_be_stated`). The resource's other body
facts are recorded as before. A resource that only views one that hides a pointer still records its
`contains` fact.

Three unit tests in `src/surface/proof/raise_lower_audit.rs` used that fact to check that a hidden
pointer keeps its name when facts are written back as source. They now check it on facts the body
states, such as `aligned(next, 8)`:
`a_bare_unfold_names_its_selected_witness`,
`a_returned_witness_stays_bound_when_the_resource_is_observed`, and
`observing_a_private_child_publishes_its_existential_body_fact`, which was named
`observing_a_private_child_publishes_an_existential_containment_fact`.

One existing kernel test states the opposite of before. A returned word equal to `address(hidden)` no
longer makes `hidden` the pointer the callee closed the body with, since another pointer can have that
address: `existential_binding_does_not_take_the_recorded_word_origin`, named
`existential_binding_retains_the_recorded_word_origin` before.

Reading back over calls that return a record costs the same at any number of calls here. Its scaling
test, `a_read_is_carried_back_over_each_call_that_returns_a_record_in_constant_work`, compared tiny
increases with each other, and now allows the noise the file allows for a step of that size.

## Correct proofs this refuses

9bc6163f01 against master 76ea823d2f on 10,853 test programs, most of them written to break this rule:

| Accepted by | Programs |
|---|---|
| Both | 5,445 |
| Only master: false, undefined, or a contract no caller can meet | 486 |
| Only master: correct, with a way round | 205 |
| Only master: correct, without one | 9 |
| Only this branch: correct | 304 |
| Only this branch: false (the loop gap at the end of "Freed blocks") | 2 |
| Neither | 4,402 |

- 156 of the 205 are a loop that has no `owns` clause or lists the box. It needs `owns bx(b); invariant b->p == x;`, or, if it
  leaves the box alone, `owns` with only what it writes.
- 8 of the 9 state `contains` or `separate` of a resource that hides a pointer. 1 has an `or` in the resource, and only the
  callee's `ensures` says that the pointer was kept.
- Of 1,769 programs written like ordinary code, none are lost: both accept the same 1,579. Master refuses 72 of them since #8315 and
  #8316. If a repair brings those back, 6 of them may be refused here: the pointer is in another folded box, and its block ends where
  the freed one starts. Unfolding that box before the call and folding it afterwards works in all 6.

In detail: True `separate`, `contains` and `viewable` facts about these resources are refused, as above. Four
tests show it, such as `one_of_two_equal_resources_contains_what_it_opened_rejected`. So the memory
a call touched can no longer be proved separate by going through such a resource; in the two edited
proofs `close()` finds what it needs without that step. Also:

1. A loop that opens such a resource, or calls a function that borrows it, has to own it. In a function
   with `owns r(0);`, `while (n > 0) { lend(0); n = n - 1; }` is refused until the loop says
   `owns r(0);`. The callee may hand `r(0)` back around another pointer, so the loop can write memory
   outside the write set it inherits. Click says the loop "may write memory the function gained after it
   was entered; declare what the loop writes with an `owns` clause".
2. A resource folded earlier on the path opens again with a new pointer after:
   - a call that transfers a resource with a body, or a branch with an arm that folded one that hides
     a pointer;
   - a loop that owns a resource with a body, or has no `owns` clause. A loop with only memory or
     abstract resources in its `owns` clauses keeps it, so a loop that writes `*out` needs `owns *out;` for a pointer saved before it
     to equal the one read after it. A loop that owns the resource can carry the pointer in an
     invariant such as `h->d == old(h->d)`. A pointer that no memory outside the resource and no
     field records cannot be carried over such a loop;
   - a `branch` whose `ensuring` lists the resource, even when no arm folded it;
   - a `with` block on any resource, even an empty block. Only the resource the block opens keeps
     its pointer; the ones nested in it do not.

   To keep the pointer, unfold the resource before the loop or the branch, own what it holds across,
   and fold it afterwards. Instead of `with(p) { ... }`, unfold `p` and fold it again. Folding the
   resource into one that takes the pointer as an argument also works.
3. A resource folded into one that has a `field` comes out with a new pointer. The only way round is
   to keep it outside. Folding into a resource without fields keeps the pointer.
4. Two equal resources that each hide only an abstract token cannot both be opened and folded back.
5. Two equal resources opened together fold back only under the names they were opened by.
6. After the program writes to a hidden cell, a fold that names its result cannot state the body
   fact it has to prove, and is refused with "internal error: Click could not express the
   requirement". A fold without a name works.
7. After a fold that names its result, `unfold` gives a pointer not known to equal the old one. A
   fold without a name keeps it.
8. A function that views `q`, gets a resource from a call, opens it and frees the block it hides now
   has to state that the block is separate from `q[0..1]` after the `unfold`, with one `have`.
9. A pointer some resource hides may be to a new block after a call that can return a resource hiding
   one, a loop that owns a declared resource, a lock, a thread's join, or arms that folded differently.
   Comparing one with a pointer not shown to be to a live object is then refused, even when the
   resource was held since entry or hides no heap block.


    Also refused then, without an equality the contract or an invariant states: `x = b->p; g(b);` where
    the contract of `g` says nothing of `b->p`, and any later use of `x`, `x == 0` included. `g` may free
    the block and allocate another. `ensures b->p == old(b->p)` on `g` makes it pass.
10. After a call that may free a hidden block, a pointer that the resource may mean by it is not usable:
   when the resource compares the hidden pointer with it under a condition, in an `or` or with a
   choice, and the facts at the call do not decide it. Examples are `fact n == 1 implies q == x`,
   `fact q == x or q == y` and `fact q == (if n == 1 { x } else { y })`. This also holds where the
   pointer turns out to be another one, as in `if (n != 1) { ... x ... }`. Decide it before the call
   then: with a proof `if n == 1 { ... } else { ... }`, or, when it is about the hidden pointer itself,
   by unfolding the resource, using a proof `if` on the pointer and folding it again. A pointer the
   caller still holds memory at stays usable.
11. A call that borrows a resource hiding a block, beside a view the caller holds or a live mutex, is
   refused unless the resource is known to own every byte of the block. `owns allocation(q, 8); owns
   q[0..1];` is not enough, and neither are bytes owned only `if n == 1` with `n` open: the view or the
   mutex may be in the rest, which the call can free. A proof cannot get round it when only part is
   owned. The contract has to own the whole block.
12. A call is not given several units of a resource that hides a block and owns only part of it, such as
   `n of part(x)`, while the caller keeps ownership of anything else, which may be the other part
   (`a_call_is_not_given_units_that_own_part_of_a_hidden_block`). The contract has to own the whole block.
13. A resource with two hidden pointers that says `fact p == x; fact q != p;` and gives the block at `q` away
   leaves `x` unusable. The two addresses differ, but `p` may still point inside that block.

A proof helper (`tactic`) that takes a resource and gives it back counts as a call, so the
resource's pointer is new after it. A repair of the `with`, `field` and
named-fold cases is prepared separately. Which of two equal resources `unfold(r(0))` opens can also
change after a call that views one of them; names avoid that.

## Freed blocks

Every resource that hides a pointer carries a record of the earlier pointers its block may have had
(`InstanceOrigin`):

1. What a call, a loop or a branch's arms give back may each be any block that was given there. They
   share one record of it. A resource with no record may be any the path has named.
2. When a block ends, by a `free`, a call or a loop's passes, every pointer on its record is dead. One
   function finds them (`earlier_names_of`).
3. A name is left out only when the function still holds memory there, or a contract or invariant shows
   that its block is in another resource that is still held.

So a place that makes a resource and records nothing gives a refusal, not a false proof. An earlier
version looked for the ways a name could reach a block, and missed an equal name for the owner
(`a_block_freed_after_a_call_given_its_owner_by_an_equal_name_is_unusable`, also for a loop and a branch)
and a resource nested in a lent one
(`a_block_freed_from_a_resource_nested_in_a_lent_one_is_unusable`).

Two changes outside the rule repair correct programs. A read at `at(loop(0).head, ...)` keeps its name
when the head records freed blocks
(`a_store_through_the_current_pointer_follows_a_loop_that_lends_its_owner`). And `fold` takes the pointer
the body's equation reads once another was stored there
(`two_owners_fold_again_after_their_blocks_are_swapped`; master refuses this fold).

One false claim about a freed block that master accepts is refused here. A function receives a
resource from one call and gives it to another that frees the block it hides. The body says the
hidden pointer is `x`, and `x` was still usable
(`a_hidden_block_received_and_freed_leaves_its_pointer_unusable`).

A block freed at the address an integer holds is also found through a pointer with that address. When
the body and the caller tie their pointers to one integer with different tags, as `w == address(q) + 3`
and `w == address(x) + 1` do, `x` may be inside the block and is not usable once it ends
(`a_pointer_into_the_block_a_tagged_word_carries_is_not_used_after_a_call`,
`a_pointer_a_tagged_word_may_carry_is_not_used_after_a_call`). A pointer just outside the block is
refused too, as on master
(`a_pointer_beside_the_block_a_tagged_word_carries_is_not_used_after_a_call`).

When the body leaves open which pointer the block is, no fact can say so after the call, because
nothing names the block then. The call records instead that each pointer of the caller's the body may
mean may have been freed, and a later use of one is refused
(`a_pointer_a_condition_may_mean_is_not_used_after_a_call`,
`a_pointer_an_or_may_mean_is_not_used_after_a_call`,
`a_pointer_an_open_choice_may_mean_is_not_used_after_a_call`,
`a_pointer_an_inequality_may_mean_is_not_used_after_a_call`,
`a_pointer_equal_to_one_a_call_may_have_freed_is_not_used`). Nothing else follows from the record. A
call whose hidden block is not used again verifies
(`a_call_may_free_a_hidden_block_that_the_caller_does_not_use_again`,
`a_pointer_the_caller_still_owns_is_not_the_one_a_call_freed`). A count known only from a fact is
seen too (`a_call_that_takes_a_count_known_to_be_one_frees_a_hidden_block`).

Since #8079 a new block is not compared with a pointer that may be stale. A block that a returned
resource hides is new under every name the resource gives it
(`a_hidden_block_is_still_new_after_a_later_call`, `a_hidden_block_is_still_new_after_a_refold`).
A callee that borrows such a resource may put a new block in it, so the comparison is refused after
that call too. Master accepts it
(`a_block_hidden_in_a_lent_resource_may_be_new_after_the_call`).
A loop that owns such a resource, a lock, a join and a published payload can also bring in a new block
(`a_hidden_block_may_be_new_after_a_loop`, `a_hidden_block_may_be_new_in_a_later_iteration`).

Still accepted, as on master: the use of a pointer tied to a directly owned freed block only by an
equal integer address, and the use of an alias of a hidden block that a call or loop may have freed,
when the resource owns it only in a case that is not known, or when the call returns another hidden
block. A follow-up covers the second.

When a call takes the block at `r` and gives back a resource that hides a block, as `owns pool(7)` does, `r` is
refused afterwards unless the contract says that the resource holds it
(`a_block_a_call_may_have_hidden_is_not_used_after_it`, `a_block_a_call_hid_is_usable_after_it`).

A pointer that a loop body saves in a local is not tied to its block after the loop, on master and here, for
any pointer. Master cannot verify a loop that lends a box whose nested resource hides its pointer; this change
can, so such a loop now reaches that gap, in 2 of the test programs. `docs/concepts/undefined-behavior.md` lists it.

Which blocks a resource hides is decided by the resource, not by how a fold spelled the pointer
(`a_block_stored_in_a_box_is_not_used_after_a_loop_lends_it`,
`a_pointer_is_not_used_after_a_loop_lends_the_box_its_block_was_swapped_into`,
`a_pointer_is_not_used_after_a_free_through_a_box_folded_across_a_call`). A box that was never lent keeps its
block (`a_pointer_from_a_box_kept_beside_one_given_away_is_usable`,
`a_pointer_from_a_box_that_was_never_lent_is_usable`,
`a_pointer_is_usable_after_a_call_lends_the_box_its_block_was_swapped_out_of`).

A call may take a hidden block while the caller holds a view or a mutex is live, when it is known to
own every byte of the block: whatever else the caller holds is then not in it. No goal is stated,
since none could name the resource (`a_call_frees_a_hidden_block_beside_a_view`,
`a_call_replaces_a_hidden_block_beside_a_live_mutex`). Otherwise the call still owes that the block is
separate (`a_call_frees_a_hidden_block_a_view_may_reach`,
`a_call_frees_a_hidden_block_owned_under_an_open_condition`,
`a_call_frees_a_hidden_block_a_live_mutex_may_be_in`). Master refuses the call beside a view when the
resource is consumed.

When the body says which pointer the block is, before the call and after it, the call returned the
block it took (`a_loop_lends_a_named_hidden_block_beside_written_memory`). A call's writes and its free
of a hidden block are recorded under the same name, so what the caller knows of other memory survives
both (`a_value_survives_a_call_that_frees_a_named_hidden_block`).

A resource with a field and a hidden pointer can be folded with the field written anew, where master
stops with an internal error (`a_fold_keeps_a_hidden_pointer_and_names_a_field_anew`).

A correct program master refuses now verifies: another argument is usable after a hidden block is
freed (`another_pointer_is_usable_after_a_hidden_block_is_freed`).

## Testing

`folded_owners_of_a_family_ignore_members_of_other_families` pins the work of one lookup. A step for each resource
family is now counted, so its numbers go from (1, 0) to (3, 2), the same at 4, 16 and 64 other members.

Three existing tests change what they expect or use:

- `a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it` now verifies and is named
  `a_witness_block_owned_at_an_offset_survives_a_call_that_may_replace_it`. `a_held_resource_that_cannot_be_read_at_the_exit_is_a_classified_refusal`
  used the same resource and now uses one that is still refused.
- The program in `a_fold_names_the_let_pointer_it_cannot_determine_rejected` now verifies, because the fold finds the pointer in the cell
  that `where b->p == w` names. It is kept as `a_fold_finds_a_let_pointer_that_a_cell_holds`. The refusal test uses a `where` that names no cell, and the
  message lists a stored pointer among what a fold looks for.

When a file has a resource that hides a pointer, the cost of one call grows with the square of the number of conditional resources in it.

After a call frees a hidden block, the caller's facts name it by a pointer the caller can write, not by one that only the callee's body
reads. The unit test is `a_call_ties_a_freed_hidden_block_to_what_its_caller_can_name`.

Run on 9bc6163f01: Clippy, 11,970 unit tests, 2,671 scaling tests, the example, `mdtests` and documentation tests, all passing.
`scripts/audit.sh fact-stability` has 0 failing lines. `scripts/audit.sh raise-lower` has 19, each in a file where master has at least
as many. Two nightly tests, run by name, pass: `charon_iterator_item_rewrites_keep_the_nested_pointee_type` and
`charon_iterator_loans_outlive_the_cursor_and_require_backing`. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43GLgtkeh6ZwgAWAVrQ
