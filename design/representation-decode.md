# Typed reads from representation equality

Status: accepted (2026-12-24). [Every step](#order-of-work) is
implemented. The rule that recognized `memcpy`'s contract, which this page first
kept, [was removed](#what-happened-to-cell-transfer) on 2026-12-30. The [prototype](#prototype-evidence) added two function declarations to a scratch
build and stated the laws as assumed interface theorems.

## Design check

- **Part:** simple tactics and the library (fast) for the law; memory (fast)
  for the initialization fix. No new search.
- **Why this part:** a proof names the law with `apply`, and expanded proofs
  need the same step. A copy's initialization is part of the call transition.
- **Fast:** the law builds one read, one snapshot and one equality from its
  arguments. The version of each comes from the existing block-keyed
  selection. The initialization fix records one run under the destination
  address. Neither reads the fact store. See [cost checks](#cost-checks).
- **Slow:** none. `close()` uses the resulting equalities by congruence, as it
  does today. Expansion writes the `apply` steps the author wrote.
- **Fact-stable:** the law adds equalities and changes no lowered term. The
  initialization fix changes which reads are allowed, not the terms they
  produce. Its test for an initialized source already runs at each call.
- **Failure:** a missing slice, wrong offset or short copy leaves an open goal.
  A read of unwritten storage is still refused at the read.

## Problem

`memcpy` promises
`representation(destination[0..bytes]) == old(representation(source[0..bytes]))`.
That is an ordinary fact, but no law turns it into a statement about a typed
read. Typed values come from a separate route:

1. `FunctionContractInterface::representation_transfer` recognizes one shape
   of contract. The range must be `[0..n]` with `n` a `uint64` parameter, and
   every resource input must be an unconditional memory borrow, with a single
   writable one.
2. `representation_copy_cell_moves` copies the cells the source memory already
   holds, at constant offsets.

A caller of a function that receives `const int *s` usually holds no cell for
`*s`. A wrapper outside the recognized shape has no transfer at all, even where
its postcondition is proved. With default proofs, at `d144cd4a`:

| Program | Result |
| --- | --- |
| `int y; memcpy(&y, &x, sizeof(y))`, `x` an `int` parameter | Verifies |
| The same copy from a parameter `const int *s` | "read of uninitialized storage" |
| `memcpy(d, s, sizeof(*d))` on struct pointers, for `d->x == old(s->x)` | Open goal. `*d = *s` verifies. |
| A verified wrapper that copies 8 bytes, not `n` | Its caller cannot read the copied pointer |
| A verified wrapper that also owns an unrelated `int` | Its caller cannot read the copied pointer |

## Proposal

### 1. A decoding function and one law

Add an opaque function from a snapshot to a typed value, and a law that relates
it to a read at **one** program point:

```text
function decode<T>(r: Representation) -> T;

axiom decode_load<T>(p: T*) {
    ensures p[0] == decode<T>(
        representation((p as Pointer) as (uint8*), 0u64, sizeof(T)));
}
```

To carry a value across a copy, apply the law to the source before the call
and to the destination after it. The call's postcondition equates the two
snapshots, and congruence equates the two decodings. For a member, slice the
postcondition to the member's bytes first with `bytes::representation_slice`.
This is the per-type `decode<T>` of [loads](loads.md#the-model), with a
snapshot as its argument.

**Why not a law over two arrays?** The direct form, "equal snapshots of `a`
and `b` give equal `load<T>`", cannot be applied to a copy today. The two arrays
are at different states, and `apply` refuses a clause whose `load<T>` or cast
would not follow its own array. The one-point law needs no new rule there.

**Why it is sound.** Read a snapshot as a sequence of fragments, each with its
initialization and any pointer origin
([representation](representation.md#snapshots)). The law says a typed read
is a function of those fragments and `T`, and of nothing else, such as the
address. Three consequences need care:

- Equal numeric bytes still prove nothing about snapshots, so pointer origins
  cannot be forged. No converse is added.
- The law grants no permission, lifetime, alignment or effective type. A C
  read keeps every check it has.
- The law says nothing about whether a decoding is valid. A copy into a `_Bool`
  stays refused, as `representation_copy_initialization` does now.

`T` starts as the integer types and object pointers. Floats, `_Bool`, function
pointers and abstract types wait until each has a regression.

*Implemented as three laws*, because `T` must be limited: a library value such
as Rust's `Vec<T>` also stands for its heap contents, which its own bytes do not
determine. `bytes::decode_signed<T: intn>` and `bytes::decode_unsigned<T: uintn>`
use the existing integer bounds, and `bytes::decode_pointer<T>` takes a `T**`.
`void **` is not covered, since a type argument must have a size. A
[member after the first](../mdtests/decode_reads_the_members_of_a_copied_struct.md)
also needs `representation_shift`, so that law landed with these.

### 2. Mark a fully initialized copy as initialized

*Implemented for local destinations.* `representation_copy_initialization`
returned `None` for a fully initialized source. The call then kept the
destination's old initialization, so an unwritten destination stayed unwritten.
Writing *more* of the source could make a proof
[fail](../mdtests/memcpy_of_written_bytes_initializes_an_unwritten_destination.md).

The call now records the destination span when every source byte has evidence:
it was written, zeroed or `defined`. Three cases stay as they were:

- **A source that is only untracked**, such as `*s` under `views *s`. Its padding
  may be unwritten, so the copy must not make those bytes
  [readable](../mdtests/memcpy_of_a_viewed_struct_does_not_initialize_its_padding.md).
  An `int` has no padding, so a copy from a viewed `const int *s` into an
  unwritten local [is readable](../mdtests/decode_reads_a_copied_value.md).
- **A heap destination.** It has no declared type and takes the source's
  (C11 6.5p6), so copied bytes alone do not make a typed read
  [valid](../mdtests/byte_representation_untyped_source_frontier.md).
- **A symbolic span**, which needs a separate rule.

### 3. Two small companion laws

```text
axiom representation_byte(a: uint8[], b: uint8[], lo: uint64, hi: uint64, i: uint64) {
    requires lo <= i;
    requires i < hi;
    requires representation(a[lo..hi]) == representation(b[lo..hi]);
    ensures a[i] == b[i];
}

axiom representation_shift(a: uint8[], k: uint64, n: uint64) {
    requires to_integer(k) <= to_integer(k + n);
    ensures representation(a + k, 0u64, n) == representation(a, k, k + n);
}
```

*Implemented.* The first is a theorem, not an axiom: it follows from the slice,
shift and `decode_unsigned` laws.

The first lets a wrapper promise only `representation` and still give its
callers `bytes::equal`. The second relates `memcpy(d + k, s, n)` to the range
`d[k..k + n]`. The current slice and join laws need the same bounds on both
sides, so they cannot do that.

## Prerequisites

Both were found by the prototype, and both are gaps in their own right.

- **Pointer spelling.** *Fixed.* A snapshot no longer depends on the bounds of
  the pointer that names its bytes, so both casts below give
  [equal snapshots](../mdtests/representation_ignores_the_cast_that_names_the_bytes.md).
  The casts themselves still differ: one is a view of the whole object, and the
  other keeps the pointer's bounds. Before the fix: after `memcpy(d, s, 4)` with `int *d`, a proof cannot
  restate the held equality as `representation(d as (uint8*), 0u64, 4u64)`. It
  must write `(d as Pointer) as (uint8*)`. Diagnostics print both as
  `representation(d, 0u64, 4u64)`, so the goal looks identical to a fact in
  scope. After `(unsigned char *)(void *)d` in C, only the direct cast works.
  This breaks the [raise-lower principle](../docs/internals/raise-lower-principle.md):
  either the two casts are one value, or the output must show the difference.
- **Generic equality.** *Fixed.* Before the fix: the generic law above is refused with "comparison has
  types T and T". The prototype used one law per type. Fix the comparison, or
  ship one law for each supported type.

## Prototype evidence

The scratch build declared `decode_i32` and `decode_ptr`. An interface file
stated `load<int32>(a + i) == decode_i32(representation(a, i, i + 4u64))` and
its pointer counterpart as theorems without proofs. The proofs used explicit
`apply` steps.

| Case | Result |
| --- | --- |
| `d->x` and `d->y` after a struct copy | Verifies |
| `d[0]` after `memcpy(d, s, 4)` on `int *` | Verifies |
| `d[0]` after an 8-byte copy on `int **` | Verifies |
| Copy from `const int *s` into `int y = 0` | Verifies |
| The same into an unwritten `int y` | `y == old(s[0])` is proved. The return is refused until step 3 relates `defined(s[0])` to its bytes. |
| `d[0]` through a wrapper that copies 4 bytes | Verifies |
| `bytes::equal` from equal snapshots, by `representation_byte` | Verifies |
| `d->x == old(s->y)` after a struct copy | Refused, as it should be |
| `d[0]` after copying 2 of 4 bytes | Refused, as it should be |

The prototype did not test `representation_shift`, a dereference through a
pointer recovered by the law, expansion and replay, or cost. The implementation
does. Symbolic element offsets are still untested.

## What happened to cell transfer

The first version kept it: a simple copy verified with no proof steps, and it
carried initialization, which the first laws did not. It was a special case for
one contract shape, so a function like `memcpy` with any difference in its
contract got less. The laws now say what was written too:

- each decoding law relates `defined(p[0])` to `written<T>` of the snapshot;
- `defined_signed`, `defined_unsigned` and `defined_pointer` relate a value's
  `defined` to that of its bytes;
- `representation_part`, `written_part`, `copied_byte` and `copied_bytes` are
  theorems for parts and ranges.

With them `representation_transfer`, `representation_copy_cell_moves` and
`representation_copy_initialization` were deleted, and step 1 below with them. A
copied value costs its `apply` steps for `memcpy` as for
[any function](../mdtests/any_function_can_copy_bytes_like_memcpy.md). One thing
the old rule gave is gone: a bit-field in a partly written byte, for which there
is no law.

## Not covered

- **`memcpy(&a[i], &x, sizeof(x))`** with a symbolic `i` is refused before any of
  this, for lack of `owns a[i][0..4]`. That is a resource question.
- **C++ `memcpy`** makes no `representation` promise. It also omits the C
  interface's non-null requirement for a zero count, which needs a check of its
  own.

## Cost checks

- Apply `decode_load` beside 8, 32, 128 and 512 unrelated cells, facts and
  stores to the same block. Work per application should stay flat up to
  indexing factors.
- Grow the struct from 2 to 32 members, reading one. Work should not depend on
  the member count.
- Repeat an initialized copy beside 8 to 512 unrelated initialized runs, and
  over growing spans. Recording the span should add constant work up to
  indexing factors.

## Order of work

Each step is one PR with regressions for its accepted and refused cases.

1. The initialization fix. *Done for local destinations, then replaced by the laws.*
2. The pointer spelling, with the held fact restated as a goal. *Done.*
3. `decode` and its law for `int32` and object pointers, then the other
   integer types, and initialization from a typed `defined` source. Include
   the two refused cases, a dereference through a
   recovered pointer, and expansion. *Done.*
4. `representation_byte`, and a two-part append with `representation_shift`.
   *Done.*

## Decisions

The maintainer accepted these on 2026-12-24.

1. The law is the one-point `decode` form, not a typed read that `apply`
   carries at each array's own state.
2. `close()` does not apply the law. A struct copy through `memcpy` needs a
   short written proof. An automatic version would be a separate slow-part
   change.
3. The initialization fix lands first.
