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

The refusal covers only a comparison where Click sees both objects. In a
function that compares two pointer parameters it is accepted, and the proof
takes `p == q` to agree with comparing the two addresses as integers. GCC at
`-O2` can answer the two differently, so do not rely on such a result for a
one-past-the-end argument.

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

<!-- verified-example: mdtests/freed_pointer_equality_rejected.md -->
```c
int *q = p;
free(p);
return q == p;
```

After `q = realloc(p, n)`, the same holds of `p`: its value is ordinary, and nothing
reads or writes through it until `q` is known to be null. Until then `p` also does not
count as shown live in a comparison with another block's pointer.

## Comparing two pointers

`==` and `!=` between two pointers require that each is shown to point to a live
object, or that one is shown to be null. Otherwise one may be a pointer kept from a
freed block whose address the other's block took over, and GCC may then use either
pointer for the other. The refusal is `comparison of two pointers that are not both
shown to point to live objects`. Where the pointers came from does not matter: the
`free` may be in a caller or a callee.

A pointer is shown to point to a live object when

- it is to a global, a local or an allocation that has not ended;
- the function owns or views a byte at it, or at the start of the object it is
  formed from, or owns its `allocation(q, size)`;
- a folded resource held or viewed with it as an argument owns some byte of its
  object, or its allocation, in every case where the pointer is not null
  (`mdtests/a_new_block_is_compared_with_a_pointer_any_held_resource_shows_live.md`).
  Click asks the first 8 owned resources that name the pointer, the first 8 owned
  under a name such as `owns b: box(q)`, and the first 8 viewed.

A `viewable` fact does not show it, nor does a pointer known not to be null.

The comparison is also allowed when the two are formed from one pointer, as `p` and
`p + n` are, and when the facts decide it without assuming that it is meaningful:
the addresses are known to differ, or the two are known to be one pointer. A fact
`(q as uint64) != (n as uint64)` does the first; `q != n` does not. A fact that the
addresses are equal does not allow it
(`mdtests/a_proof_case_does_not_allow_a_comparison_with_a_stale_pointer.md`).

A function that compares a parameter with another pointer therefore needs a clause
that says the parameter's object is live, such as `views stop[0..1]`. A sentinel
that may be null needs a resource with both cases, or a split on null before the
comparison. A pointer inside a folded resource is shown once the resource is
unfolded.

Integers made from two pointers follow the same rule where they are used together:
`(uintptr_t)q == (uintptr_t)n`, `(uintptr_t)n - (uintptr_t)q`, and a call given both
are refused with `use together of integers made from two pointers that are not both
shown to point to live objects`. Converting one pointer is always allowed. A 64-bit
integer read from memory counts as made from every pointer whose integer the last 16
memory steps may have stored there.

Known unsound gaps remain:

- a folded resource lent to a call and given back still shows as live a pointer
  saved from it before the call, although the call may have replaced its block;
- of integers, when the verifier no longer sees which pointer one came from: it was
  converted in a called function or returned by one, converted in a loop or in an
  arm of an `if` and used after it, kept in memory across a call, a loop or a join,
  stored in fewer than 64 bits, or the pointer is past the first 256 terms of its
  value;
- of a pointer converted back from such an integer, or read from a cell that one was
  written to;
- of integers whose bytes were copied from the pointers one part at a time, unless a
  contract states the copy with `representation`;
- of the two integers after each is converted to floating point;
- of each integer with a third one, as in `x == (uintptr_t)q && x == (uintptr_t)n`;
- in a contract the C code does not show, such as an extern `same(p, q)` whose
  `ensures` says that its result is whether the addresses are equal.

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
returns a record by value returns its contents and is unaffected. A `return` of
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
