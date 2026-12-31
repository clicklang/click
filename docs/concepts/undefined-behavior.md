# Undefined behavior

Click proves more than postconditions: it also checks that the modeled C
execution is safe under the function's requirements.

For scalar code, signed overflow is often the first place this appears.

<!-- verified-example: mdtests/increment_requires_no_overflow.md -->
```c
int32 increment(int32 x) {
    return x + 1;
}
```

This contract is incomplete:

<!-- verified-example: mdtests/increment_without_requires.md -->
```click
int32 increment(int32 x) {
    ensures increments: result == x + 1;
}
```

If `x` is `2147483647`, then `x + 1` overflows signed `int32`, which is C
undefined behavior. The proof needs:

<!-- verified-example: mdtests/increment_requires_no_overflow.md -->
```click
requires x < 2147483647;
```

## Common UB obligations

Click currently models obligations for cases such as:

- signed `int32` and `int64` overflow (narrower types promote to `int32`
  first),
- division or remainder by zero,
- `INT_MIN / -1` and `INT_MIN % -1`,
- invalid shift counts,
- invalid signed left shifts,
- out-of-bounds memory access,
- pointer arithmetic that leaves the pointed-to object, or an object whose
  size is known only through the ranges the state holds,
- reads of uninitialized automatic storage,
- loads, stores, and pointer operations through a freed allocation.

The [runtime-errors table](../reference/coverage.md#runtime-errors-checked)
lists every checked error for C, C++, and Rust.

## Pointer arithmetic stays inside the object

C11 6.5.6p8 defines `p + k` only when the result points at an element of the
array object `p` points into or one past its end. For a local array or a heap
allocation Click checks the displacement against the object's size. A pointer
parameter, or any symbolic or loaded pointer, has no recorded size; the
`owns`, `views`, and `viewable` ranges the function holds for it are the only
bounds Click knows, so the result must lie in one of them, its one-past end
included:

<!-- verified-example: mdtests/pointer_arithmetic_past_a_viewed_range_is_refused.md -->
```c
int32 *q = p + 1000;
```

is refused under `views p[0..4]` as `pointer arithmetic left the pointed-to
object`, while `p + 4`, `p + 0`, and `p + i` under
`requires 0 <= i and i <= 4` verify
(`mdtests/pointer_arithmetic_within_a_viewed_range_is_accepted.md`). When the
facts leave the bound open, the formation owes it as an obligation, the way a
local array's bound is owed. A pointer whose object has no held range owes
nothing at formation; the access through it is what is refused.

Rows of a two-dimensional array are checked for subscripts and row pointers,
but not for an element pointer: after `int *p = &m[0][0];`, Click lets `p` run
on into `m[1]`, which C does not allow.

Equality across objects is decided from the objects alone, except for the
one configuration C leaves to object placement: a pointer one past the end of
one object compared with the start of another (C11 6.5.9p6). That comparison
is refused, naming the one-past-the-end operand, rather than answered:

<!-- verified-example: mdtests/a_one_past_the_end_pointer_is_not_compared_with_another_object.md -->
```c
int32 a[2];
int32 b[2];
return (a + 2) != b;
```

The refusal covers only a comparison where Click sees both objects. In a
function that compares two pointer parameters it is accepted, and the proof
takes `p == q` to agree with comparing the two addresses as integers. GCC at
`-O2` can answer the two differently, so do not rely on such a result for a
one-past-the-end argument.

Comparing the starts of two objects, two pointers into one object, or a
pointer with null is unaffected
(`mdtests/pointers_into_distinct_objects_compare_unequal.md`). See the
memory model's [Blocks and pointers](memory-model.md#blocks-and-pointers).

## Freed pointers are indeterminate

When `free` ends an allocation's lifetime, C11 6.2.4p2 makes the value of
every pointer into that allocation indeterminate, and Annex J.2 lists using
such a value as undefined behavior. A load or store through the pointer is
refused as an invalid memory access. Operating on the pointer value itself is
refused too:

- `==` and `!=`, including a comparison with null;
- `<`, `<=`, `>`, and `>=`;
- pointer subtraction and adding or subtracting an integer offset;
- testing its truth in `if`, a loop condition, `?:`, `!`, `&&`, or `||`;
- converting it to an integer by a cast, or to `_Bool` by a cast, an
  assignment, a `return` from a `_Bool` function, or passing it as an
  argument to a `_Bool` parameter;
- passing it, itself or in a field of a struct passed by value, to a function
  applied by its contract, which was proved for arguments that have a value
  (`mdtests/freed_pointer_contract_argument_rejected.md`).

The diagnostic names the operation that uses the pointer, for example
`use of a pointer into a freed allocation` followed by the line
``operation: `p < end` ``.

<!-- verified-example: mdtests/freed_pointer_equality_rejected.md -->
```c
int *q = p;
free(p);
return q == p;
```

A pointer counts as freed when its own block holds an allocation base the
path has deallocated by the current point: the exact base, or an offset into it.
Copies count too: a pointer restored through a byte-representation copy is
refused in the same way
(`mdtests/a_copy_of_a_freed_pointer_is_not_compared_with_null.md`). When a recent
store or copy surely wrote such a pointer to a cell, and a later store to an
undecided element may have replaced it, the cell counts as still holding it,
unless the facts show that the pointer read is another one, null, or to a live
object. A store of a freed pointer to an element that only may be the one read
does not count, nor does a byte copy made before a `realloc` in between: those
uses are not yet refused.

A call that takes a resource and does not return its block frees the block,
whether the resource owns it directly, beside a `field`
(`mdtests/a_block_owned_through_a_field_is_not_usable_after_a_call_frees_it.md`),
or through a named child
(`mdtests/a_block_owned_through_a_named_child_is_not_usable_after_a_call_frees_it.md`).

A block may also be named from a pointer that lies in it. After
`consumes allocation(x - 1, 8)`, `x` counts as freed
(`mdtests/a_pointer_into_the_middle_of_a_freed_block_is_unusable.md`), and so
it does for `x - n` when the constant bounds known for `n` put `x` inside the
block
(`mdtests/a_pointer_a_bounded_distance_into_a_freed_block_is_unusable.md`).
Bounds that do not decide it leave `x` usable. After
`consumes allocation(x - 2, 8)`, `x` is the end of the block, and counts as
freed unless it is known to be in a live object
(`mdtests/a_pointer_at_the_end_of_a_freed_block_named_from_it_is_unusable.md`).

A known equality ties a pointer to the freed block as well: the result of a
call whose contract ensures `result == x`, a parameter with `requires r == p`,
a pointer that the path found `== p` in a condition
(`mdtests/a_pointer_a_comparison_found_equal_to_a_freed_one_is_not_usable.md`),
or a pointer equal to a place inside the block. The equality can be learned
before or after the free
(`mdtests/a_freed_pointer_returned_by_a_call_is_refused.md`). A pointer copied
from an allocation's result before the null check is tied to the block too
(`mdtests/a_pointer_copied_before_its_null_check_is_refused_once_freed.md`,
`mdtests/a_pointer_a_call_returned_before_its_null_check_is_refused_once_freed.md`).
The block's end is a place in it
(`mdtests/a_pointer_to_the_end_of_a_freed_block_is_not_usable.md`). When the
verifier cannot tell whether the place is inside, it refuses the use.

A pointer known to be in a live object, or at its end, stays usable, since a
live object can start where the freed one ended: static storage, or an object
the function owns or views part of
(`mdtests/a_live_object_at_the_end_of_a_freed_block_stays_usable.md`). Pointer
equality must say which object that is; two addresses a comparison found equal
do not. If the function holds only a part after the pointer, the pointer must
be the freed block's exact end; if only a part before it, the block's exact
start, with a constant end of the part. At any other place in the block the use
is refused
(`mdtests/a_pointer_inside_a_freed_block_with_held_neighbours_is_not_usable.md`,
`mdtests/a_pointer_between_a_freed_block_and_held_cells_stays_usable.md`).

A place at a variable index, `r == p + n`, is outside when a constant or a
constant bound is known for `n`: `n == 4`, `n > 3` or `n < 0` for a block of
three elements. At `n >= 3` it may be the end, and stays usable only if it is
in a live object
(`mdtests/a_pointer_at_an_index_bounded_outside_a_freed_block_is_compared.md`).
A lower bound on an unsigned 64-bit `n` is not used yet; state its exact value.

Up to three displacements are followed between a pointer and the block, with any
equalities between them, such as `u == r` and `r == p + 1`
(`mdtests/a_freed_pointer_reached_through_a_call_and_an_offset_is_refused.md`).
Each equality must give the pointer that is used, or the next one on the way to
the block, alone on one side; which side does not matter
(`mdtests/a_freed_pointer_is_followed_whichever_way_its_equality_is_written.md`).
An equality that gives the block's own start from the pointer, such as
`p == r - 1`, is followed too
(`mdtests/a_pointer_known_to_lie_in_a_freed_block_is_unusable.md`), and so are
equalities to several freed blocks, in any order
(`mdtests/a_pointer_displaced_from_two_freed_blocks_is_checked_against_both.md`).
Any chain of equalities at constant distances is followed exactly, however many
others there are
(`mdtests/a_freed_block_is_found_past_any_number_of_unrelated_equalities.md`).
At distances that are not constant, such as `r == p + n`, one step is followed,
from the pointer that is used itself. At most four such equalities are kept for
a pointer. With more, every use of it after a `free` is refused unless it is
known to be live. Two such steps, or one after a constant step, are not
followed. Comparisons in the program at constant distances, such as
`if (r == q + 1)`, are followed like the equalities
(`mdtests/a_pointer_a_comparison_displaced_from_a_freed_one_is_not_usable.md`),
also through several pointers
(`mdtests/pointers_compared_equal_share_their_place_in_a_freed_block.md`). A
comparison at another distance, such as `if (r == p + n)`, is not.

An object is known to be live when a held resource covers its first byte or
holds its allocation, under any pointer known to be equal
(`mdtests/a_live_object_past_a_freed_block_is_usable_under_another_name.md`).

A symbolic pointer the verifier cannot tie to a freed block keeps its ordinary
meaning, with one exception below. That includes a pointer returned by a call
whose contract does not say which block it points into. If an `ensures` names a
pointer that the result is or may be, as `result == q or result == 0` does, the
result is freed once that pointer is
(`mdtests/a_pointer_a_call_may_return_is_not_used_after_its_block_is_freed.md`,
`mdtests/a_pointer_a_call_may_return_is_used_after_another_block_is_freed.md`).

When a call takes the allocation at `x` and returns one, `ensures result != x`
says that the block at `x` did not come back, so it counts as freed
(`mdtests/a_pointer_is_not_usable_after_a_call_returns_another_block.md`,
`mdtests/a_pointer_stays_usable_beside_a_call_that_returns_another_block.md`),
unless the call also gives back a resource that names `x` and may hold the block
(`mdtests/a_pointer_stays_usable_while_a_named_resource_may_keep_its_block.md`,
`mdtests/a_block_stays_usable_when_the_resource_that_names_it_may_hold_it.md`,
`mdtests/a_block_stays_usable_when_the_resource_that_names_it_owns_it.md`). It may
not when the contract gives the case it is in and that case owns nothing, or when
the only blocks it owns are others
(`mdtests/a_block_is_not_usable_when_the_resource_that_names_it_is_in_an_empty_case.md`,
`mdtests/a_block_is_not_usable_when_the_resource_that_names_it_owns_another.md`).
A call that takes the blocks at `x` and `y` and says that the one it gives back
is `y` has not given back the one at `x`
(`mdtests/a_block_is_not_usable_after_a_call_stores_the_other_one_it_took.md`,
`mdtests/a_block_stays_usable_while_a_call_may_have_stored_it.md`).
If the contract does not say which one it gives back, each of the two may have
been freed
(`mdtests/a_block_is_not_usable_after_a_call_that_may_have_stored_another.md`).
A block that a returned list or other resource defined by a `match` or an `if`
could own at its own parameter is not counted as freed, as when a push says
`ensures result == n` and gives back `list_at(result)`
(`mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md`,
`mdtests/a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md`).
If the contract does not say whether `result` is `x`, the call may have freed the
block at `x`, and a pointer into it may be copied but not stepped, compared or
converted. Write `ensures result == x` where it holds
(`mdtests/a_pointer_is_not_stepped_after_a_call_that_may_return_another_block.md`,
`mdtests/a_pointer_is_stepped_after_a_call_that_returns_its_block.md`). The same
holds after a loop whose passes make such a call
(`mdtests/a_pointer_is_not_usable_after_a_loop_that_may_replace_its_block.md`).

Where branches join, or a loop with several ways out ends, a local that holds a
different pointer on each path may be any of them. It is freed once one of those
is, unless this path knows that the two differ, as inside `if (z != p)`
(`mdtests/a_pointer_one_arm_took_is_used_before_its_block_is_freed.md`,
`mdtests/a_pointer_compared_unequal_to_a_block_is_used_after_that_block_is_freed.md`).
Inside `if (z == q)`, split the proof with `if z == p { ... } else { ... }`. A pointer
that came from an arm whose condition is known to have been false does not count,
so `if (c) { z = p; }` leaves `z` usable under `if (!c)` after `free(p)`
(`mdtests/a_pointer_one_arm_took_is_used_where_that_arm_was_not_taken.md`). This
needs `branch` or a proof `if`, and a condition with one path for each truth
value, which `c && d` is not. If a second flag `d` rules the arm out, write what ties
the two as `requires c == 0 or d == 0; requires c != 0 or d != 0;`. If the contract lists
the cases instead, as `(c == 0 and d != 0) or (c != 0 and d == 0)` does, state
`have c == 0;` before the use
(`mdtests/a_pointer_one_arm_took_is_used_where_a_second_flag_rules_that_arm_out.md`,
`mdtests/a_pointer_one_arm_took_is_not_used_where_a_second_flag_allows_that_arm.md`).
A block that only one path freed does not count for the
pointer the other path kept, so `if (c) { refill(b); x = b->p; }` leaves `x` usable
where `refill` frees the old `b->p`. That lasts until a call or `free` frees a block
this function did not allocate, which could be the block of either path. To use `x` after
that, split the proof before the `if`, with the rest in each arm
(`mdtests/a_pointer_is_used_after_one_path_replaced_its_block.md`,
`mdtests/a_pointer_is_used_after_a_break_that_replaced_its_block.md`,
`mdtests/a_pointer_is_not_used_after_a_box_that_one_path_refilled_frees_its_block.md`).
If only facts of one arm say that a pointer is to a block that arm freed, as a call's
`ensures b->p == old(b->p)` may, it counts as freed after the join too
(`mdtests/a_pointer_that_only_one_arm_knows_freed_is_not_used_after_the_join.md`,
`mdtests/a_joined_pointer_that_only_its_arm_knows_freed_is_not_used.md`,
`mdtests/a_joined_pointer_that_each_arm_read_again_is_used.md`).
The arms are followed
back to at most 64 pointers; a local that joins more counts as freed after any
free. A memory cell that the arms leave different is not covered, which is a known
unsound gap.

A cell the function owns or views across a free keeps its value, so a pointer
read from it afterwards is tied to the block as it was before: under
`requires b->p == p`, `b->p` is refused after `free(p)`
(`mdtests/a_freed_pointer_read_from_a_viewed_cell_is_refused.md`), also after
later writes to other storage, loops and calls
(`mdtests/a_freed_pointer_read_from_a_viewed_cell_after_a_loop_is_refused.md`).

The same holds for a cell at a symbolic index, `a[i]`, and for a global, whether
this function or one it calls frees the block
(`mdtests/a_freed_pointer_read_at_a_symbolic_index_is_refused.md`,
`mdtests/a_freed_pointer_read_from_a_global_after_a_call_is_refused.md`). Up to
four frees, calls and stores that may have changed the cell are followed between
the read and the block. A store counts as leaving the cell alone when the function
holds the cell apart from the bytes written
(`mdtests/a_freed_pointer_in_a_viewed_field_is_refused_after_a_store.md`).

A loop that may write the cell may also leave it alone, or not run. After such a loop,
and at the start of each pass, a pointer read from the cell counts as freed if the one
the cell held before the loop was freed there
(`mdtests/a_cell_freed_before_a_loop_is_not_read_as_if_a_pass_replaced_it.md`). An
invariant that says what the cell holds once a pass has run, such as
`i < n or a[0] == p`, lets it be read where the loop is known to have run
(`mdtests/a_cell_freed_before_a_loop_is_read_once_a_pass_replaced_it.md`). A cell whose
block a pass frees is not covered, nor is one that a loop may have written and whose
block is freed after the loop: known unsound gaps.

A cell of a resource still held folded is tied to the block by the resource's own
`fact`s as well: under `fact q->next == t`, `q->next` is refused once the block at
`t` is freed, by this function or one it calls
(`mdtests/a_pointer_a_folded_fact_ties_to_a_freed_block_is_refused.md`,
`mdtests/a_pointer_a_folded_fact_ties_to_another_block_stays_usable.md`,
`mdtests/a_pointer_a_returned_fact_ties_to_a_freed_block_is_refused.md`). In a
resource defined by a `match`, only the facts of a case the function's premises
decide are read
(`mdtests/a_pointer_a_decided_case_ties_to_a_freed_block_is_refused.md`). The
facts are read for this check only: a proof that needs one unfolds the resource.
A fact counts here as it would in a `requires`: `fact q->next == t or q->next == 0`
leaves the cell open, so it refuses nothing.

When a call takes a resource and frees a block it owned, the block is freed under
every name the resource's `fact`s give it. With `fact o->p == q`, a pointer known
to be the field `q` is refused too
(`mdtests/a_pointer_known_by_a_resource_field_is_not_usable_after_a_call_frees_it.md`,
`mdtests/a_pointer_known_by_a_resource_field_stays_usable_after_a_call_frees_another.md`).
A `fact` in one arm of a `match`, or in a body under an `if`, names a block that the
resource owns in that case, also when the case is not known
(`mdtests/a_pointer_a_resource_names_in_one_case_is_not_usable_after_a_call_may_free_its_block.md`,
`mdtests/a_pointer_a_resource_names_under_an_if_is_not_usable_after_a_call_may_free_its_block.md`,
`mdtests/a_block_owned_at_a_field_in_one_case_is_not_usable_after_a_call_may_free_it.md`),
but not a block that the function holds beside the resource, or one that the
contract keeps, as with `ensures h.item == old(h.item)`
(`mdtests/a_pointer_a_resource_names_in_one_case_stays_usable_when_the_caller_owns_its_block.md`,
`mdtests/a_pointer_a_resource_names_in_one_case_stays_usable_after_a_call_that_keeps_it.md`).
A `let` witness counts as the pointer that the body equates it with, in `where` or
in a `fact`
(`mdtests/a_pointer_a_resource_with_a_witness_names_is_not_usable_after_a_call_takes_it.md`,
`mdtests/a_pointer_named_through_a_witness_is_not_usable_after_a_call_may_replace_it.md`,
`mdtests/a_pointer_named_through_a_witness_stays_usable_after_a_call_that_keeps_it.md`).
A name stated only as one side of an `or`, or under a condition as in
`fact o->k == 0 implies o->p == q`, is not followed.
A name is followed through the resources inside a body too, as with `owns blk(o->p, q)`
where the body of `blk` states `p == q`, also in a case that is not known, and
`fact address(o->p) == address(q)` names a block as `fact o->p == q` does
(`mdtests/a_pointer_named_by_a_resource_inside_one_case_is_not_usable_after_a_call_may_free_its_block.md`,
`mdtests/a_pointer_named_by_a_resource_inside_a_known_case_is_not_usable_after_a_call_may_free_its_block.md`,
`mdtests/a_pointer_named_by_a_resource_inside_one_case_stays_usable_after_a_call_that_keeps_it.md`,
`mdtests/a_pointer_a_resource_names_by_its_address_is_not_usable_after_a_call_frees_its_block.md`,
`mdtests/a_pointer_in_a_later_field_named_in_one_case_is_not_usable_after_a_call_may_free_its_block.md`,
`mdtests/a_pointer_in_a_later_field_named_in_one_case_stays_usable_after_a_call_that_keeps_it.md`).
After a loop, a name shows that a block is still held only if the resource held then
states it
(`mdtests/a_pointer_a_resource_names_in_one_case_is_not_usable_after_a_loop_may_replace_its_block.md`,
`mdtests/a_pointer_a_resource_names_in_one_case_stays_usable_after_a_loop_that_keeps_it.md`).

The names the block had before a store are freed as well, unless the store is
shown to have written the cell: it may have left the cell alone
(`mdtests/a_pointer_read_before_a_store_to_folded_memory_is_not_usable_after_the_free.md`,
`mdtests/a_pointer_read_before_a_store_to_folded_memory_outlives_another_box.md`,
`mdtests/a_pointer_a_store_replaced_in_a_box_outlives_the_new_block.md`,
`mdtests/a_pointer_read_before_a_store_is_not_usable_after_a_call_frees_its_block.md`,
`mdtests/a_pointer_read_before_a_store_stays_usable_after_a_call_frees_another_block.md`).
This holds for the names the `fact`s give too
(`mdtests/a_pointer_a_field_names_is_not_usable_after_a_store_and_a_call_that_frees_it.md`,
`mdtests/a_pointer_a_field_names_stays_usable_after_a_store_and_a_call_that_frees_another.md`,
`mdtests/a_second_name_read_before_a_call_and_a_store_is_not_usable_after_the_free.md`).
Where only the caller's own `requires b->r == b->p` names the block, and the cell
`b->r` is inside a folded resource while the function stores to another object of the
same struct, the link is lost and `b->r` is still accepted after the free. This is a
gap.

A `fact` may also say where the block lies from another object, as
`fact o->r + 1 == o->p` does. A pointer to that object outside the block stays
usable. One at the block's start or end does too where something held shows the
object there
(`mdtests/a_neighbour_before_a_block_stays_usable_after_a_store_and_a_call_that_frees_it.md`,
`mdtests/a_neighbour_after_a_block_stays_usable_after_a_store_and_a_call_that_frees_it.md`,
`mdtests/the_end_of_a_block_is_not_usable_after_a_store_and_a_call_that_frees_it.md`,
`mdtests/a_pointer_inside_a_block_is_not_usable_after_a_store_and_a_call_that_frees_it.md`).
What shows it may speak of the cell the pointer is read from as it was before a store
or a call that left the cell alone on every path
(`mdtests/an_object_at_the_end_of_a_block_stays_usable_when_read_after_a_store_and_the_free.md`,
`mdtests/the_end_of_a_block_is_not_usable_when_a_call_wrote_the_cell_after_it_held_an_object.md`,
`mdtests/the_end_of_a_block_is_not_usable_when_an_arm_wrote_the_cell_after_it_held_an_object.md`).
A store counts as leaving the cell alone only where the function holds the two apart
when it uses the pointer
(`mdtests/the_end_of_a_block_is_not_usable_when_a_store_at_an_index_may_have_put_it_there.md`,
`mdtests/the_end_of_a_block_is_not_usable_when_a_store_through_a_pointer_may_have_put_it_there.md`).
If the memory stored to is in a folded resource then, the pointer is refused; unfold it
(`mdtests/an_object_at_the_end_of_a_block_is_not_shown_live_past_a_store_to_folded_memory.md`).
If only a resource still folded shows it, and the function stored to other memory
between the read of the pointer and the call, unfold that resource before the store.
A pointer to the end of a live object is refused where the freed block starts at
that address, unless the C forms it from the pointer the object is held under. A
distance that is not a constant, as in `fact o->p + o->k == o->r`, gives the block no
other name. Nor does a second `fact` about the other object, as `fact o->t == o->r` beside
`fact o->p + 1 == o->r` for a pointer known only as `o->t`. These are gaps, and such
a pointer is still accepted after the free.

A list or other resource defined by a `match` or an `if` has no definite block,
since it may be empty. When a call takes one, the blocks it could own at the
resource's own parameter, or at a pointer in one of its cells, count as freed
afterwards, unless something the call gives back could own them
(`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_frees_it.md`,
`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_returns_an_empty_list.md`,
`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_empties_the_box_that_holds_it.md`,
`mdtests/a_pointer_to_a_list_stays_usable_while_a_call_may_return_it.md`). An
allocation the caller held beside the resource cannot own it
(`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_returns_only_its_header.md`).
Neither can an allocation that the contract says is another one, by
`ensures result != p` or by naming a block the call took beside the resource,
whether it is given back on its own or in a resource that holds no other
resource, whatever its cases
(`mdtests/a_block_is_not_usable_after_a_call_returns_another_in_a_resource_with_cases.md`,
`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_returns_another_block.md`,
`mdtests/a_pointer_to_a_list_is_not_usable_after_a_call_returns_the_node_it_took.md`,
`mdtests/a_pointer_to_a_list_stays_usable_while_a_returned_node_may_be_its_first.md`).
The block's size need not be known, since blocks are told apart by where they
start: it may be a value of the resource's case, or be kept in the block
(`mdtests/a_block_is_not_usable_after_a_call_frees_it_with_a_size_from_its_case.md`,
`mdtests/a_block_is_not_usable_after_a_call_returns_another_with_its_size_inside.md`,
`mdtests/a_block_stays_usable_when_a_call_returns_it_with_another_size.md`).
A resource handed over with `moves_in` is not freed
(`mdtests/a_pointer_to_a_list_stays_usable_after_it_is_moved_into_an_abstract_owner.md`).
Any other list given back could, and the block is not looked at again if that
list is freed later. Later nodes are not covered. A list given back at other
arguments, or another resource that holds a resource, need not hold the first
node, so this accepts wrong programs, a known unsound gap: after `r = keep(p)`,
where `keep` takes one list and gives back another, a use of `p` is accepted
although the first node may have been freed. The same holds after a loop that
frees nodes only through such calls.
If the call gives nothing back, the use is refused, also when the list it takes is
inside another resource.

A resource that a call borrows with `owns`, or takes and gives back at the same
arguments, may own another block when it comes back. The blocks it could own before
the call count as freed, unless what comes back is known to own them
(`mdtests/a_pointer_is_not_usable_after_a_call_replaces_the_block_in_its_cell.md`,
`mdtests/a_pointer_is_not_usable_after_a_call_takes_a_holder_and_gives_another_back.md`).
The same holds after `pthread_join` for what the worker's contract borrows
(`mdtests/a_pointer_from_a_box_a_joined_worker_owned_may_be_freed.md`).
It also holds for the resource in a mutex, once another thread or a callee may lock
it: after the unlock, a `pthread_create` that lends the mutex, or a call that lends it
(`mdtests/a_pointer_read_under_a_lock_is_not_usable_after_the_unlock.md`,
`mdtests/a_pointer_is_not_usable_once_a_worker_may_lock_its_box.md`,
`mdtests/a_pointer_is_not_usable_after_a_call_that_locks_its_box.md`). Lock again and
read the pointer again
(`mdtests/a_pointer_read_again_under_the_next_lock_is_usable.md`).
To keep using a pointer saved from a cell of the resource, state in the callee's
contract that the cell is unchanged, as `ensures h.c == old(h.c)` does for a field
that holds it, or `ensures g.c == old(h.c)` when it consumes the resource as `h` and
produces it as `g`
(`mdtests/a_pointer_stays_usable_after_a_call_that_keeps_the_block_in_its_cell.md`).
The field may be stated by a resource inside it
(`mdtests/a_pointer_stays_usable_after_a_call_that_keeps_a_block_in_a_nested_resource.md`).

If the block is owned only in some cases of a `match`, or under an `if`, the cell is
not enough: the callee may free the block and give back a case that owns nothing
(`mdtests/a_pointer_is_not_usable_after_a_call_that_keeps_its_cell_but_not_the_case.md`,
`mdtests/a_pointer_is_not_usable_after_a_call_that_may_change_whether_its_block_is_owned.md`).
State that the case is kept too, as `ensures h.mode == old(h.mode)` does, or what the
`if` reads
(`mdtests/a_pointer_stays_usable_after_a_call_that_keeps_a_block_whose_size_has_no_stated_bound.md`,
`mdtests/a_pointer_stays_usable_after_a_call_that_keeps_what_decides_whether_its_block_is_owned.md`).
No line is needed when every case left owns the block, given that its pointer is not
null: a list whose empty case says `p == 0` is one
(`mdtests/a_pointer_stays_usable_after_a_call_when_every_case_left_owns_the_block.md`).
The same holds for loops and their invariants
(`mdtests/a_pointer_is_not_usable_after_a_loop_that_keeps_its_cell_but_not_the_case.md`).

A loop is held to more. When a pass may free a block it did not make itself, every
block that the resources the loop took could own counts as freed, unless a
resource held afterwards is known to own it. This holds after the loop and for a
local that the next pass may read, and it covers blocks reached through a cell
(`mdtests/a_pointer_is_not_usable_after_a_loop_replaces_its_block.md`,
`mdtests/a_pointer_is_not_usable_in_the_pass_after_one_that_replaced_its_block.md`,
`mdtests/a_pointer_is_not_usable_after_a_loop_replaces_the_block_in_its_cell.md`,
`mdtests/a_pointer_is_not_usable_after_a_loop_empties_the_box_of_its_list.md`,
`mdtests/a_pointer_to_a_list_is_not_usable_after_a_loop_frees_it.md`,
`mdtests/a_loop_that_replaces_a_list_with_no_field_may_free_the_old_one.md`). An invariant
such as `c == p`, or `h.c == old(h.c)` for a pointer kept in a field, says that a
block is still held. A cell that the loop only views, as with `views a[0..1]`, needs
none: no pass can change it
(`mdtests/a_pointer_to_a_list_stays_usable_after_a_loop_that_only_views_its_cell.md`).
Blocks the loop did not take, or made itself, stay as they
were
(`mdtests/a_pointer_stays_usable_beside_a_loop_that_replaces_another_block.md`,
`mdtests/a_pointer_stays_usable_beside_a_loop_that_drops_the_blocks_it_makes.md`,
`mdtests/a_list_with_no_field_stays_usable_while_a_loop_replaces_another.md`,
`mdtests/a_pointer_to_a_list_stays_usable_while_a_list_may_hold_it.md`). Later nodes
of a list are not covered. After a loop with several ways out, a block that any of
them may have freed counts as freed
(`mdtests/a_pointer_to_a_list_is_not_usable_after_a_loop_with_two_ways_out_frees_it.md`,
`mdtests/a_pointer_is_not_usable_after_a_loop_replaces_its_block_on_its_way_out.md`,
`mdtests/a_pointer_stays_usable_after_a_loop_that_keeps_its_block_on_its_way_out.md`,
`mdtests/a_loop_may_replace_a_block_on_its_way_out.md`,
`mdtests/a_loop_that_frees_a_list_may_have_two_ways_out.md`).
If the resource has a field that holds the pointer, the refusal gives the invariant to
state when no pass replaces the block
(`mdtests/a_use_after_a_loop_names_the_invariant_that_keeps_its_block.md`,
`mdtests/a_loop_that_states_it_keeps_a_block_leaves_its_pointer_usable.md`).

A pointer read from a cell is still followed to its block when the cell was
inside a folded resource that later calls were not given. When `b->p` is freed,
the values read from it before those calls count as freed too, also past stores
not shown to have written the cell
(`mdtests/a_pointer_read_before_calls_that_kept_its_box_folded_is_freed_through_the_box.md`,
`mdtests/a_pointer_read_before_calls_that_kept_its_box_folded_outlives_another_box.md`).
The resource may own the cell by any clause that places it from the resource's
parameters: `owns b->p;`, `owns a[1];`, `owns a->in.p;` or the member array
`owns a->w[0..4];`
(`mdtests/a_pointer_read_from_an_element_of_a_folded_box_is_freed_through_it.md`,
`mdtests/a_pointer_read_from_a_nested_field_of_a_folded_box_is_freed_through_it.md`,
`mdtests/a_pointer_read_from_a_member_array_of_a_folded_box_is_freed_through_it.md`,
`mdtests/a_folded_clause_of_one_element_or_field_keeps_older_pointers_usable.md`).
The same holds when a call, a loop or another thread only may have freed the block:
one that a borrowed resource owned before the call, or that a resource owns under an
`if`
(`mdtests/a_pointer_read_before_a_store_is_not_usable_after_a_call_may_replace_its_block.md`,
`mdtests/a_pointer_read_before_a_store_stays_usable_after_a_call_that_keeps_its_block.md`,
`mdtests/a_pointer_read_before_a_call_is_not_usable_after_its_box_is_given_away.md`,
`mdtests/a_pointer_read_before_a_call_stays_usable_after_another_box_is_given_away.md`,
`mdtests/a_pointer_read_before_a_call_under_a_lock_is_not_usable_after_the_unlock.md`).
The resource may have fields
(`mdtests/a_pointer_read_before_a_call_that_kept_its_box_with_a_field_is_not_usable_after_the_free.md`,
`mdtests/a_pointer_read_before_a_call_that_kept_its_box_with_a_field_outlives_another_box.md`).
A call that takes the resource and promises `ensures b->p == old(b->p)` keeps the
older pointers to the block as well, with any stores or other such calls between
(`mdtests/a_pointer_read_before_a_store_and_a_call_that_promises_it_is_not_usable_after_the_free.md`,
`mdtests/a_pointer_read_before_stores_and_calls_that_promise_it_is_not_usable_after_the_free.md`,
`mdtests/a_pointer_read_before_calls_that_promise_it_outlives_another_box.md`).
This only refuses uses, and tells a proof nothing more about `b->p`. After an
`if`, a value `b->p` had on one path counts as freed on both. Where one arm
replaced `b->p` and the old pointer is used only under the same condition, split
the proof on the condition before the first of the two `if`s, with `if c != 0 {
... } else { ... }`
(`mdtests/a_pointer_read_before_an_arm_replaced_it_in_a_folded_box_is_used_there.md`,
`mdtests/a_pointer_read_before_an_arm_replaced_it_in_a_folded_box_is_freed_on_the_other_path.md`).

A loop may not run at all, so the value `b->p` had before a loop counts as freed
with it too, whatever the loop declares or changes
(`mdtests/a_pointer_read_before_a_loop_is_not_usable_after_its_block_is_freed.md`,
`mdtests/a_pointer_read_before_a_loop_is_usable_until_its_block_is_freed.md`).
Where the loop certainly ran and moved the old pointer elsewhere, say so in an
invariant such as `i == 1 implies k.q == x`. Before the free, show with
`have i == 1` that it applies and unfold the resource that owns the pointer now: a
pointer into memory the function still owns stays usable
(`mdtests/a_pointer_a_loop_moved_to_another_box_is_usable_after_the_first_is_freed.md`).
Both hold as well for a call or an unlock that only may have freed the block, where
the memory is what the function kept beside what it gave
(`mdtests/a_pointer_read_before_a_loop_is_not_usable_after_a_call_may_replace_its_block.md`,
`mdtests/a_pointer_read_before_a_loop_stays_usable_after_a_call_that_keeps_its_block.md`,
`mdtests/a_pointer_a_loop_moved_to_another_box_is_usable_after_a_call_may_replace_the_first.md`).

This does not yet cover:

- a pointer that a loop moved from the box it was read from to another, when that
  other box is freed;
- a value read from a cell before more than 16 calls, stores, loops and branch
  joins, counted over all arms, during which a folded resource held the cell.
  Older values than that stay usable after the free;
- a value read from a cell of a folded resource before another block was freed;
- a pointer that moved from the cell of one folded resource to the cell of
  another between two calls, and is freed through the second;
- a cell that a folded resource reaches only through memory or through a
  resource inside it, such as `o->in->p` where the box at `o` contains the box
  at `o->in`;
- a pointer known only as the field of a resource, such as `s` after
  `ensures result == h.q`, when the call may free its block and the caller does not
  know in which case of a `match`, or under what `if`, the resource was, or the
  resource owns memory through a witness (`let t: … where`). Otherwise the use is refused
  (`mdtests/a_pointer_a_call_returned_is_not_usable_after_another_replaces_its_block.md`);
- a pointer saved from a cell of a resource that names its block through a witness,
  when a call, a loop or a joined worker may free the block and no `where` or `fact`
  equates the witness, or the witness plus or minus a constant, with a value read from
  the resource outside an `or` and a cast. With `let q: int32* where b->p == q` the
  use is refused
  (`mdtests/a_call_may_replace_a_block_its_resource_names_by_a_witness.md`).
  A resource that owns its allocation at an offset from such a witness, as
  `owns allocation(q - 1, 8);` does, cannot be read after the call and is refused even
  in a correct program. Name the block by the cell, `owns allocation(b->p, 8);`
  (`mdtests/a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md`);
- a use of a pointer in the pass that frees its block, when the pass then returns
  from the function and frees the block through another local, one that the loop
  assigns;
- a local that a pass copied from a cell for the next pass to use, when a call in
  the next pass frees the block. Where a pass begins, nothing says which block the
  local points to;
- a cell read after a store into the same array, such as `a[i]` after `a[0] = r`;
- an owned cell read after a loop that neither declares its resources nor states
  the cell's value. `invariant b->p == p` keeps the value, and the use is refused;
- a pointer read from a cell of a folded resource and used after the resource was
  given away, when only the resource's own `fact` says what the cell holds.
  Unfold the resource, and any resource inside it that owns the cell, again just
  before giving it away, and the use is refused. Unfolding it only for the read
  is not enough when a call comes in between, unless the calls keep a field that
  a `fact` equates with the cell;
- a cell a call may write, when its contract does not state the cell's new
  value, such as `b->p` after a call that takes `*(b->p)`, its allocation and
  `owns b->p`. With `views b->p`, or `ensures b->p == old(b->p)`, the use is
  refused;
- a pointer that `memcpy` copied into memory the function was given, such as
  `s[0]` after `memcpy(&s[0], &p, sizeof(p))`, when 15 or more writes through
  another parameter follow the copy. Click looks back through at most 16 memory
  steps for where the pointer came from. After fewer such writes, after writes
  to `s` itself, or after `s[0] = p`, the use is refused;
- the same `s[0]` after a call whose contract keeps it only as a number,
  `ensures s[0] as uint64 == old(s[0]) as uint64`, when the proof has not applied
  `bytes::decode_pointer` to the copy. After `ensures s[0] == old(s[0])` the use is
  refused
  (`mdtests/a_copied_pointer_kept_by_a_contract_is_not_compared_after_the_free.md`).
  A pointer that such promises or copies carry through more than eight reads counts
  as freed after any free, unless something shows it live or null;
- a pointer whose block a call may have freed through an abstract resource, such
  as `p` after `fin(p)` under `consumes own(p)`, where `own` is abstract. Click
  cannot see that `own` holds the block. If the contract also takes
  `allocation(p, n)`, or `own` is defined with the allocation in its body, the
  use is refused.

Such a use is not refused, which is a known unsound gap. A cell read there is a
new value that nothing ties to the freed block.

The exception is `==` or `!=` with an allocation the function made or a call
returned to it. An older pointer that equals it may have been kept from a freed
block, perhaps by a caller, and a compiler may assume the two differ. The
comparison is refused with `comparison of a new allocation with a pointer that
is not shown to point to a live object`, whether or not the function frees
anything
(`mdtests/a_new_block_is_not_compared_with_a_pointer_kept_from_a_free.md`,
`mdtests/a_new_block_is_not_compared_with_a_field_that_may_be_stale.md`). It is
allowed when the facts show that the addresses differ or that the two are one
pointer, and when the older pointer is:

- at a stated displacement in the same live block, such as the end of a buffer
  under `ensures result == a + n`
  (`mdtests/a_new_block_is_compared_with_an_end_a_contract_states.md`). If the
  contract only says `exists (k: int32) { ... and result == a + k }`, name the
  place with `let k = obtain(...)` before the comparison
  (`mdtests/a_new_block_is_compared_with_a_place_a_contract_does_not_name.md`);
- to an object the function owns or views
  (`mdtests/a_new_block_is_compared_with_a_viewed_pointer.md`);
- known to be null
  (`mdtests/a_new_block_is_compared_with_a_known_null_pointer.md`);
- null or held, after a split on the two and an `unfold`
  (`mdtests/a_new_node_is_compared_with_an_unfolded_list_head.md`).

Otherwise compare before the free
(`mdtests/a_pointer_compared_before_the_free_keeps_the_answer.md`).

A new block may have no name yet: a call returned it inside a folded or
abstract resource, or a loop whose body calls or allocates replaced one. After
either, a pointer that a call returned or that is read from memory counts as
possibly new, whether or not the resource is unfolded
(`mdtests/a_block_still_folded_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_pointer_a_call_reads_from_a_folded_resource_may_be_new.md`,
`mdtests/a_block_in_an_abstract_owner_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_block_a_loop_renewed_is_not_compared_with_a_stale_pointer.md`).
Lending such a resource to a call has the same effect, since the call may
replace a block in it: after lending a list, `h->next == q` needs `q` to be
owned or viewed at its first byte, as by `views q->next`. Memory unchanged
since entry, or that the function kept across the call, still holds older
pointers (`mdtests/an_element_kept_across_a_call_is_not_its_new_block.md`).
So does a cell of a resource kept folded across the call, when a clause of the
body names the cell by the resource's arguments, as `owns b->p` does
(`mdtests/a_box_kept_folded_across_calls_still_holds_older_pointers.md`). After
an `if`, every arm must have kept it
(`mdtests/a_box_both_arms_leave_folded_still_holds_older_pointers.md`). After a
loop, the loop must not have listed the resource
(`mdtests/a_box_a_loop_does_not_list_still_holds_older_pointers.md`). Click looks
back over at most 16 calls, joins and loops; past that, the comparison is refused
as for a new block. Leaving the resource unfolded across the calls keeps the cell's
value, so nothing is looked back for. A loop counts as making a block when it
allocates, or calls a function that returns an allocation or a resource that may
hold one, such as an abstract one
(`mdtests/a_loop_whose_calls_return_no_block_hides_none.md`).
Storing a new block's pointer has the same effect on reads that may be of that
cell, such as `a[k]` after `a[0] = n`
(`mdtests/a_stored_new_block_read_at_an_unknown_index_is_not_compared_with_a_stale_pointer.md`).
Facts such as `0 < k` that place the read elsewhere allow the comparison, as
does overwriting the cell first. Click looks back through at most 16 memory
steps for this, those in the arms of an `if` included, and not past a call
(`mdtests/an_element_apart_from_a_stored_new_block_is_compared_with_any_pointer.md`).
It looks past a loop only if no loop so far may have stored any pointer but null,
whole or by bytes, or called a function
(`mdtests/a_field_is_compared_after_a_loop_that_clears_another.md`,
`mdtests/a_new_block_a_loop_copied_by_bytes_is_not_compared_with_a_stale_pointer.md`).
Past a loop or an `if`, a pointer stored in the cell has to be null, passed in, or
read as it was at entry
(`mdtests/a_pointer_an_if_may_have_made_new_is_not_compared_after_a_loop.md`).
A loop may move a new block's pointer when a statement of its body reads one from
where it was at entry, or may: it names a local that holds one, reads memory that
may hide one, copies an object, casts an integer to a pointer, or calls a function
that is given one or could find one in memory. Such a loop counts as storing it if
it stores any pointer but null or calls a function. So does a call given one
(`mdtests/a_new_block_a_loop_stored_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_loop_put_in_a_global_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_call_stored_is_not_compared_with_a_stale_pointer.md`).
A pointer returned by a call that was given a new block may be to that block, and
so may one in a record it returns, unless the contract says which older pointer it
is, as `ensures result == q` does
(`mdtests/a_new_block_a_call_may_return_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_returned_in_a_record_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_stored_as_a_calls_result_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_pointer_a_call_returns_in_place_of_a_new_block_is_compared.md`).
Every pointer local such a loop assigns may be to a new block after it, so state
which older pointer it is, as `invariant z == q` does.
One that held a new block before the loop may still hold it, whatever the body does
(`mdtests/a_new_block_a_loop_may_have_left_in_place_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_loop_left_in_a_local_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_loop_passed_on_as_an_expression_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_loop_passed_on_as_an_integer_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_pointer_a_loop_took_from_elsewhere_is_compared_after_it.md`).
A local that branches join with different values may be to a new block when an arm
holds one in it, and so may one that the ways out of a loop do
(`mdtests/a_new_block_an_arm_left_in_a_local_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_new_block_a_break_left_in_a_local_is_not_compared_with_a_stale_pointer.md`,
`mdtests/a_pointer_no_arm_took_from_a_new_block_is_compared_after_the_join.md`).
After a loop, an invariant that a local equals a pointer passed in, `z == p`,
says the same
(`mdtests/an_invariant_says_a_pointer_is_not_a_loops_new_block.md`).

This also refuses some correct code: a new node compared with a pointer the
function does not own, although nothing was freed. So is a block a pool hands
out, compared with a pointer given to it before, unless the contracts say the
two are one pointer (`mdtests/a_pool_may_return_the_block_it_was_given.md`),
because the pool may have freed it
(`mdtests/two_returned_blocks_are_not_compared_after_one_is_given_away.md`). A
`viewable` pointer, or one only known not to be null, is not shown to point to
a live object. The addresses differ when `(q as uint64) != (n as uint64)` is
known; `q != n` does not say that. Knowing that the two addresses are equal
does not allow the comparison either
(`mdtests/a_proof_case_does_not_allow_a_comparison_with_a_stale_pointer.md`).

Integers made from two such pointers are checked where they are used together:
`(uintptr_t)q == (uintptr_t)n`, `(uintptr_t)n - (uintptr_t)q`, and a call given
both are refused with `use together of integers made from a new allocation and
from a pointer that is not shown to point to a live object`
(`mdtests/integers_of_a_new_block_and_a_stale_pointer_are_not_compared.md`,
`mdtests/integers_of_a_new_block_and_a_stale_pointer_are_not_subtracted.md`,
`mdtests/integers_of_a_new_block_and_a_stale_pointer_are_not_passed_together.md`).
A 64-bit integer read from memory counts as made from every pointer whose integer
the last 16 memory steps may have stored there, as `u[k]` does after
`u[0] = (uintptr_t)n`. Facts that place the read elsewhere, or overwriting the cell
first, exclude that store
(`mdtests/an_integer_of_a_new_block_read_at_an_unknown_index_is_not_compared_with_a_stale_pointers.md`,
`mdtests/integers_apart_from_a_stored_one_of_a_new_block_are_compared.md`).
Converting a pointer to a block a call returned, when nothing shows the block
still live, is refused by itself
(`mdtests/a_block_given_away_is_not_converted_to_an_integer.md`).

For these integers and for the pointers, a folded resource held or viewed shows its
argument live when its body owns some byte of the object it points to or its
allocation, always or unless the pointer is null, or passes it to a resource that
does. Every arm of a `match` must do so or state that it is null. A resource held
`k` times shows it only when `k` is known to be positive
(`mdtests/a_resource_held_zero_times_does_not_show_its_pointer_live.md`). Owning
`allocation(q, size)` shows `q` live too. Click asks the first 8 owned resources
that name the pointer, the first 8 owned under a name such as `owns b: box(q)`, and
the first 8 viewed
(`mdtests/integers_of_a_new_block_and_a_live_or_null_pointer_are_compared.md`,
`mdtests/a_new_block_is_compared_with_a_pointer_any_held_resource_shows_live.md`,
`mdtests/a_folded_resource_shows_a_pointer_every_arm_owns_or_makes_null_live.md`,
`mdtests/a_folded_resource_that_may_be_empty_does_not_show_its_pointer_live.md`).

Known unsound gaps remain, where the verifier does not see that one side is a
new allocation or does not check the comparison:

- in a function given both pointers, or that reads them from memory;
- with a pointer known to have only the same address as the new one, by
  `(uintptr_t)k == (uintptr_t)n`;
- of integers made from the two, when the verifier no longer sees which pointer
  an integer came from: it was converted in a called function or returned by
  one, converted in a loop or in an arm of an `if` and used after it, kept in
  memory across a call, a loop or a join of branches, or stored in memory in
  fewer than 64 bits, or the
  pointer is past the first 256 terms of the integer's value;
- of a pointer converted back from such an integer, as in
  `(int *)u[k] == q` after `u[0] = (uintptr_t)n`, or by a called function that
  was given the integer and returns the pointer;
- of a pointer read after a loop, a call or a join of branches from a cell that
  such an integer was written to, as through a union with a pointer and an
  integer member, or was copied to in an arm of an `if`;
- of integers whose bytes were copied from the pointers one part at a time by
  the program, or by a called function, unless its contract states the copy as
  `memcpy`'s does, with
  `ensures representation(d[0..n]) == old(representation(s[0..n]))`. Such copies
  are checked, back through the last 16 writes;
- of the two integers after each is converted to floating point, as in
  `(double)(uintptr_t)q == (double)(uintptr_t)n`;
- of each integer with a third one, as in
  `x == (uintptr_t)q && x == (uintptr_t)n`;
- of a new local's address with a pointer to a local that has ended.

After branches that join under one interface, a block freed in either branch
counts as freed.

The same operations are refused on a pointer to a local whose lifetime has
ended, by the end of its block or the return of its function
(`use of a pointer to a local whose lifetime has ended`). Moving the pointer
is not a use, and a load or store through it is an invalid memory access.
So are they on a pointer that a known equality ties to that local alone, such as
the result of a call, unless it is shown to be null or in a live object
(`mdtests/a_pointer_a_call_returned_to_an_ended_local_is_not_usable.md`).

<!-- verified-example: mdtests/a_pointer_to_an_ended_local_may_be_moved.md -->

A `return` of the address of the function's own local, or of a local whose
block has ended, leaves the caller a pointer whose address is unknown. No
contract, invariant or `have` can prove it null, non-null, or equal to or
different from another pointer, including a copy of the same address stored
elsewhere: GCC returns null for `return &x;` and Clang does not
(`mdtests/the_returned_address_of_a_local_is_unknown.md`). A function that
returns a record by value returns its contents and is unaffected. A `return` of
a pointer known to be such an address only through a fact, such as a callee's
`ensures result == p`, is refused, since the fact does not hold of what GCC
returns (`mdtests/the_address_of_a_local_is_not_returned_through_a_call.md`).
The contract of a function that returns such an address does not say so: its
callers may use the pointer, and that use is not refused.

Both refusals need a fact that places the pointer in one object. An equality
does, and so does `exists (k: int32) { ... and result == a + k }`, the usual
contract of a search, although it does not name the place
(`mdtests/a_pointer_a_search_returned_to_an_ended_local_is_not_usable.md`). It also
places a pointer in a block that is freed later
(`mdtests/a_pointer_a_search_returned_to_a_freed_block_is_not_usable.md`). An
implication counts once its premise is known in the form it is written: `n >= 1`
does not match a premise `n > 0`. A fact that leaves the object open refuses
nothing, so the use or `return` is accepted: `result == a or result == b`, an
implication whose premise is not known in that form, and `exists k { result ==
t[k] }`. A `return` of a local's address under such a fact still has the value
the fact gives it, which GCC may not keep. A comparison in C, `if (r == &x)`,
shows equal addresses, not one object, and places nothing.

After `q = realloc(p, n)`, `p` may already be freed, so these operations on it
are refused until `q` is compared with null
(`mdtests/a_pointer_cannot_be_compared_while_its_realloc_is_undecided.md`).
So are they on a pointer that a known equality ties to `p`, such as the result of
a call
(`mdtests/a_pointer_a_call_returned_cannot_be_compared_while_its_realloc_is_undecided.md`,
`mdtests/a_pointer_a_call_stored_in_a_field_cannot_be_offset_while_its_realloc_is_undecided.md`),
and on a copy that `memcpy` left in a cell
(`mdtests/a_byte_copy_of_a_pointer_is_not_compared_while_its_realloc_is_undecided.md`).
On the path where `q` is null, the block is still alive and `p` keeps its
ordinary meaning.

Only operations on the value are uses. Reading the pointer out of a variable
or a structure field, storing it, passing it to a pointer parameter of a
function whose body is executed at the call, returning it from a
pointer-returning function, and a pointer-to-pointer cast all move the value
without using it. A different
live pointer is unaffected, so testing it against null is still fine. The
common idioms therefore verify:

<!-- verified-example: mdtests/freed_pointer_set_to_null_verifies.md -->
```c
free(p);
p = 0;
```

<!-- verified-example: mdtests/freed_pointer_guarded_free_verifies.md -->
```c
if (p != 0) {
    free(p);
}
```

Compare pointers before the free, as
`mdtests/byte_representation_compare_before_free.md` does, when a program needs
the answer.

## A `_Bool` read owes a byte of 0 or 1

A write through `unsigned char *`, `memcpy` or `memset` can leave any byte in
a `_Bool`, and a byte other than 0 or 1 is no value of the type (C23
6.2.6.1p5). A read therefore owes that the byte is 0 or 1, unless a `_Bool`
store of the same function wrote it. A `_Bool` local or parameter whose address
is never taken has no other writes, so reading it owes nothing. Where branches
join, every arm must have stored it; a loop keeps the byte of a local its body
only assigns, and a pass that writes it another way is refused. A memory clause
for a whole struct object, a `_Bool` field or a `_Bool` global states this of
each `_Bool` it names: a caller proves it, and an `owns` clause returns it. In a
`loop` block, `owns *p;` keeps it as an invariant, and `owns p->n;` leaves the other
members and their facts alone. Copying a struct owes nothing; reading the
copied member does.

A function that copies arbitrary bytes over a whole struct cannot return it
under `owns *p;`. Write `owns uninitialized(*p);` when it may leave any byte
there, or require the source's flag byte to be 0 or 1. The proof then carries
the byte across the copy with one `instantiate`. The callee must promise
`bytes::equal`: `representation` equality alone does not give a byte's number.

Write the fact yourself for an array element, a named resource's body, or a
loop that writes the object without declaring it:

- `requires (r as (uint8*))[i] <= 1u8;` for element `i` of an array at the
  start of `*r`;
- `fact ((&p->on) as (uint8*))[0] <= 1u8;` in a resource body;
- `invariant ((&p->on) as (uint8*))[0] <= 1u8` in the loop, or
  `invariant (&o as (uint8*))[0] <= 1u8` for a local `o` the loop body takes the
  address of;
- `have (&o as (uint8*))[0] <= 1u8 by close();` for a local, after the call that
  was given its address, or `fact` of the same in a `branch ensuring` block.

Checked examples: `mdtests/a_bool_read_owes_a_byte_of_zero_or_one.md`,
`mdtests/a_bool_read_after_a_copy_of_a_good_byte.md`,
`mdtests/a_bool_read_after_a_byte_write_is_refused.md`,
`mdtests/a_bool_local_written_through_its_address_is_refused.md`,
`mdtests/a_bool_local_written_on_one_branch_is_refused.md`,
`mdtests/a_bool_local_read_owes_a_byte_only_once_its_address_is_taken.md`,
`mdtests/a_bool_local_assigned_on_every_path_keeps_its_byte.md`,
`mdtests/a_loop_that_writes_a_bool_local_through_a_stored_pointer_is_refused.md` and
`mdtests/a_bool_read_after_a_representation_copy_is_refused.md`.

## A cast that drops `volatile` is not checked

An access to an object declared `volatile` through a nonvolatile pointer is
undefined (C11 6.7.3p6). Click does not check this, a known gap: with
`volatile int v`, `*(int *)&v = 1` is accepted as an ordinary store. Only the
explicit cast gets there, since an
[implicit conversion that drops `volatile`](../reference/language/c.md#sequential-scalar-and-pointer-qualified-volatile-objects)
is rejected.

## Requirements are safety facts

A requirement can be needed even when the mathematical postcondition looks
obvious:

<!-- verified-example: mdtests/int32_division_excludes_its_overflow_pair_from_bounds_and_disequalities.md -->
```click
requires y != 0;
requires y != -1;
ensures result == x / y;
```

The requirements are not just saying "assume division is meaningful." Each
rules out a bad C execution: `y != 0` excludes division by zero, and `y != -1`
excludes `INT_MIN / -1`, the one `int32` quotient that overflows. `y != 0`
alone is not enough, as
`mdtests/int32_division_by_a_nonzero_divisor_may_still_overflow.md` shows.

## Debugging UB failures

When a proof fails because of undefined behavior, look for the operation that
needs a safety fact:

- arithmetic needs numeric bounds,
- division needs nonzero divisors,
- shifts need valid counts and representable results,
- memory access needs viewable ranges and index bounds.
- pointer arithmetic on a parameter needs the result inside a held `owns`,
  `views`, or `viewable` range, its one-past end included.
- local reads need an assignment on every path that reaches them.
- pointer comparisons, differences, truth tests, and integer conversions need
  the pointer's allocation to still be live.

The right fix is usually a requirement, a loop invariant, or a narrower
contract. Do not hide the obligation in the postcondition; Click needs the fact
before the C operation executes.
