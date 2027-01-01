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
- loads and stores through a freed allocation, and operations on a pointer to a
  local whose lifetime has ended.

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

In a function that compares two pointer parameters, Click does not see the
objects. There the pointers must be shown live, which the end of an array is not
([Comparing two pointers](#comparing-two-pointers)).

Comparing the starts of two objects, two pointers into one object, or a
pointer with null is unaffected
(`mdtests/pointers_into_distinct_objects_compare_unequal.md`). See the
memory model's [Blocks and pointers](memory-model.md#blocks-and-pointers).

## Freed pointers keep their value

When `free` ends an allocation, a load or store through any pointer into it is
refused as an invalid memory access, and so is a second `free`. The pointer value
itself stays what it was. C11 6.2.4p2 calls it indeterminate; GCC and Clang do not
treat it so, and Click follows them
([C model differences](c-model-differences.md#pointers-to-a-freed-block)). So a freed
pointer can be tested for null, compared with, ordered against or subtracted from
another pointer into the same block, displaced inside its old bounds, converted to an
integer, stored, passed and returned. When the function allocated the block itself, its
bounds end with it, so a new `p + 1` after the `free` is refused as arithmetic that left
the object; compute it before.

<!-- verified-example: mdtests/freed_pointer_equality.md -->
```c
int *q = p;
free(p);
return q == p;
```

After `q = realloc(p, n)`, the same holds of `p`: its value is ordinary, and nothing
reads or writes through it until `q` is known to be null. Until then `p` also does not
count as shown live in a comparison with another block's pointer.

## Pointers to an ended local

A pointer to a local whose lifetime has ended, by the end of its block or the
return of its function, has no usable value: GCC returns null for `return &x;` and
Clang does not. A load or store through it is an invalid memory access, and these
operations are refused with `use of a pointer to a local whose lifetime has ended`:

- `==` and `!=`, including a comparison with null, `<`, `<=`, `>` and `>=`;
- pointer subtraction, and adding or subtracting an integer offset;
- testing its truth in `if`, a loop condition, `?:`, `!`, `&&` or `||`;
- converting it to an integer or to `_Bool`;
- passing it, itself or in a field of a struct passed by value, to a function
  applied by its contract.

Reading the pointer out of a variable or a structure field, storing it, returning
it, and a pointer-to-pointer cast move the value without using it.

<!-- verified-example: mdtests/a_pointer_to_an_ended_local_may_be_moved.md -->

The operations are refused too on a pointer that a known equality ties to that local
alone, such as the result of a call, unless it is shown to be null or in a live object
(`mdtests/a_pointer_a_call_returned_to_an_ended_local_is_not_usable.md`).

A `return` of the address of the function's own local, or of a local whose
block has ended, leaves the caller a pointer whose address is unknown. No
contract, invariant or `have` can prove it null, non-null, or equal to or
different from another pointer, including a copy of the same address stored
elsewhere: GCC returns null for `return &x;` and Clang does not
(`mdtests/the_returned_address_of_a_local_is_unknown.md`). A function that
returns a record by value returns its contents and is unaffected. A pointer that
only may be such an address keeps its value where the proof joined the arms of an
`if`, `?:`, `switch` or `goto`, or after a loop, also when it is then read back
from a cell or returned by a call, so what Click proves about it holds for a GCC build only with
`-fno-isolate-erroneous-paths-dereference`
([optimizer promises](../reference/cli/capture.md#optimizer-promises)). A `return` of
a pointer known to be such an address only through a fact, such as a callee's
`ensures result == p`, is refused, since the fact does not hold of what GCC
returns (`mdtests/the_address_of_a_local_is_not_returned_through_a_call.md`).
The contract of a function that returns such an address does not say so: its
callers may use the pointer, and that use is not refused.

Both refusals need a fact that places the pointer in one object. An equality
does, and so does `exists (k: int32) { ... and result == a + k }`, the usual
contract of a search, although it does not name the place
(`mdtests/a_pointer_a_search_returned_to_an_ended_local_is_not_usable.md`). An
implication counts once its premise is known in the form it is written: `n >= 1`
does not match a premise `n > 0`. A fact that leaves the object open refuses
nothing, so the use or `return` is accepted: `result == a or result == b`, an
implication whose premise is not known in that form, and `exists k { result ==
t[k] }`. A `return` of a local's address under such a fact still has the value
the fact gives it, which GCC may not keep. A comparison in C, `if (r == &x)`,
shows equal addresses, not one object, and places nothing.

## Comparing two pointers

Every `==` and `!=` between two pointers in the program owes one requirement,
whether or not anything was allocated or freed. For `a == b` it is the first of
these that the proof can show:

- `a == 0` or `b == 0`;
- both are live: `viewable(a[0..1])` and `viewable(b[0..1])`;
- `same_allocation(a, b)`;
- `a == b`, the same pointer and not just the same address;
- `address(a) != address(b)`.

A `void *`, a function pointer and a record pointer are shown live by one byte,
`viewable((a as (uint8*))[0..1])`. A comparison with a null constant, of two
pointers that the C computes from one pointer, or of a pointer with itself owes
nothing. No other fact makes the requirement disappear: a known fact only makes it
quick to prove.

An old pointer kept from a freed block can have the address of a newer block. GCC
and Clang may then decide the comparison from the blocks and not the addresses, so
its answer is not reliable
([what the compilers do](c-model-differences.md#reused-addresses),
`mdtests/a_pointer_parameter_not_shown_live_is_not_compared.md`). Nothing about a
pointer parameter says that it is live, so state it:

<!-- verified-example: mdtests/two_viewed_pointers_are_compared.md -->
```click
int32 same(int32* a, int32* b) {
    views a[0..1];
    views b[0..1];
    ensures result == 0 or result == 1;
}
```

Prefer `views a[0..1]` to `requires viewable(a[0..1])`. Click keeps a view through
loops, calls and frees, while a `viewable` fact is about the memory where it was
proved. A later store, call, allocation or free ends its use for a comparison: the
pointer's block may have been freed since, and Click does not guess
(`mdtests/a_viewable_fact_does_not_outlive_a_call_that_may_free.md`,
`mdtests/a_pointer_a_comparison_found_equal_to_a_freed_one_is_not_usable.md`). Other contracts that work are `requires a == 0 or viewable(a[0..1])`,
`requires same_allocation(a, b)`, and, for a pointer that is only compared,
`requires a == b or address(a) != address(b)`, which the caller proves while both
blocks are live.

Memory that is owned or viewed where the comparison runs is live, so a contract that
says `owns *a` needs nothing more, before or after a store
(`mdtests/owned_objects_are_compared_after_a_store.md`). Memory inside a folded
resource does not count, so keep the resource unfolded until after the comparison.
Owned memory counts even if it is not initialized. `allocation(p, n)` alone does not,
since `n` may be 0 and two empty blocks may share an address. A function that returns a block should produce its memory too, as
`produces uninitialized(result[0..n])` does
(`mdtests/two_live_returned_blocks_have_different_addresses.md`,
`mdtests/blocks_that_may_be_empty_may_share_an_address.md`). The end of an array is
not live, even if the array is: it may be the start of another one, and Clang then
returns a wrong result
([the run](c-model-differences.md#the-end-of-an-array),
`mdtests/the_end_of_an_array_is_not_compared_with_another_array.md`,
`mdtests/a_pointer_past_a_held_array_is_not_compared_with_another_block.md`).

The implicit closer proves the requirement of a statement such as
`r = a == b;`. The condition of an `if` or a loop is different: no search runs
there, and the requirement must follow from what is owned, viewed or known before the
condition is evaluated. The comparison's own answer does not count
(`mdtests/a_branch_does_not_prove_its_comparisons_requirement.md`,
`mdtests/a_loop_does_not_prove_its_comparisons_requirement.md`). Where ownership does
not show it, write one of the alternatives above as it stands, in a `have` before the `branch` or in an
`invariant` for a loop condition. In `k > 0 && p == q` the comparison runs only when
`k > 0`, so the fact may be stated under that condition, as in
`invariant k > 0 implies (p == q or address(p) != address(q))`
(`mdtests/a_loop_invariant_states_a_comparison_under_the_condition_before_it.md`,
`mdtests/rb_ascent_parent_link_guard.md`). A cursor that walks an
array needs only the invariant that places it, such as `invariant p == b + c` for
`end = b + n`: two steps from one pointer are one pointer or have different addresses,
whether `b` is live, null or freed
(`mdtests/a_cursor_is_compared_with_an_end_stepped_from_one_pointer.md`). Where the two
are separate parameters, state `same_allocation(p, end)`, which a caller shows from
`a != 0` (`mdtests/a_cursor_is_compared_with_the_end_of_its_array.md`). One that ends at a live
sentinel needs `invariant viewable(p[0..1])` and `views end[0..1]` in the contract
(`mdtests/a_cursor_is_compared_with_a_sentinel.md`).
A longer form counts only when it is nested as the
error message prints it, `A or (B or (C or D))`. A contract that says
`a == 0 or viewable(a[0..1])` needs a proof `if a == 0 { ... } else { ... }` around an `if`
that compares `a`. The ends of two different blocks cannot be compared.
`click expand` writes nothing for a condition, because nothing
was searched for.

State a fact about a pointer that a loop or a branch changes in an `invariant`,
or in `branch ensuring { ... }`
(`mdtests/a_pointer_a_loop_took_from_elsewhere_is_compared_after_it.md`,
`mdtests/a_pointer_no_arm_took_from_a_new_block_is_compared_after_the_join.md`).
For an element of a table of live pointers, `instantiate` the `forall` that says so. For
another pointer read from memory, prove which pointer it is and rewrite with that
(`mdtests/a_field_is_compared_after_a_loop_that_clears_another.md`). For one held in a
folded resource, `unfold` the resource first
(`mdtests/a_new_node_is_compared_with_an_unfolded_list_head.md`). Comparing before the
free also works
(`mdtests/a_pointer_compared_before_the_free_keeps_the_answer.md`).

Two pointers with equal addresses need not be equal pointers, so
`address(a) == address(b)` neither proves the requirement nor gives `a == b`
(`mdtests/a_proof_case_does_not_allow_a_comparison_with_a_stale_pointer.md`).

### Integers made from pointers

Comparing the addresses as integers does not avoid the problem, since a compiler can
see which pointer each integer came from. These owe a requirement too:

- a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) where one side contains a pointer
  converted to an integer and the other is not a constant. Each such pointer must
  be null or live
  (`mdtests/an_integer_of_a_freed_block_is_not_compared_with_a_new_block.md`,
  `mdtests/integers_of_a_freed_and_a_new_block_are_not_ordered.md`,
  `mdtests/shifted_integers_of_a_freed_and_a_new_block_are_not_compared.md`,
  `mdtests/pointer_address_unrelated_integer_undecided.md`);
- arithmetic on two such integers from different objects, as in
  `(uintptr_t)a - (uintptr_t)b`
  (`mdtests/a_difference_of_a_freed_and_a_new_blocks_integers_is_refused.md`,
  `mdtests/integers_of_a_new_block_and_a_stale_pointer_are_not_subtracted.md`);
- a call given such an integer together with another one or with a pointer
  (`mdtests/integers_of_a_new_block_and_a_stale_pointer_are_not_passed_together.md`).

Comparing two plain conversions, `(uintptr_t)a == (uintptr_t)b`, owes the
requirement of `a == b`, stated for one byte. Tagging a pointer owes nothing by itself,
as in `(uintptr_t)p + color`; comparing the tagged word does
(`mdtests/an_integer_made_from_a_pointer_is_tagged_freely.md`,
`mdtests/rb_parent_family.md`). Converting a pointer to an integer and back gives the same
pointer, and comparing it with the original owes nothing.

For an `int32* q` held by `views q[0..1]`, the byte form is a smaller range of the
same memory. If `close()` does not prove it, apply
`click::separation::viewable_restrict`
(`mdtests/a_resource_held_at_least_once_shows_its_pointer_live.md`), or write
`views (q as (uint8*))[0..1]` in the contract.

Click looks at the first 256 parts of an integer for its pointers. A comparison whose
pointer is past them is refused
(`mdtests/an_integer_with_a_pointer_converted_too_deep_inside_it_is_not_compared.md`).

Click follows a pointer's origin only through the value being used. It does not follow
an integer through memory, a loop, a join of branches, a call or a byte copy. These are
known unsound gaps:

- an integer that is a parameter, that a called function returned, or that was read
  from memory. Compared with another such integer, it owes nothing. Compared with
  one that shows its pointer, only that pointer's requirement is owed, and a false
  result can be proved
  ([what GCC does](c-model-differences.md#a-known-gap-an-integer-from-elsewhere));
- two integers each compared with a third, as in
  `x == (uintptr_t)a && x == (uintptr_t)b`, when `a` was live at the first and
  freed before the second;
- integers converted to floating point before they are compared.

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
