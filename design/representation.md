# Object representations in Click contracts

## Design check

- **Part** — Fast. Forming a snapshot, executing a byte store, checking a
  footprint and applying a contract all have to work in expanded proofs.
- **Fast** — Snapshot construction selects a version point by storage block,
  just as an array reference does. An indexed store reads the range selected
  by its base and the saved fragment of a private local by binding. It adds at
  most three equalities. Contract construction lists the equalities between a
  current and an entry snapshot, and a call evaluates their bounds, so that a
  later pointer comparison can look through the copy.
- **Slow** — Existing proof search can close equalities and arithmetic.
  The proof names the sequence laws to apply. Expansion and replay use the
  ordinary call, loop and equality rules. There is no new search strategy.
- **Scale** — See [cost checks](#cost-checks). Logical range length and
  unrelated memory should add no work to a symbolic induction step.
- **Fact stability** — The selected array version, index and C operation
  determine the terms. Facts can discharge bounds, access and separation
  obligations. They cannot select a different fragment for a byte.
- **Failure** — Missing proof of a postcondition, a missing slice or a
  wrong loop boundary leaves an ordinary open goal. A missing source
  permission, possible uninitialized read or invalid typed access fails
  at the operation that needs it.

## The contract

The [C interface](../library/c/string.interface.click) states two independent
guarantees for `memcpy`. Numeric clients use `bytes::equal`. Clients that
recover a typed value use
`representation(destination[0..bytes]) == old(representation(source[0..bytes]))`.
The [compiler comparison](../docs/concepts/c-model-differences.md) explains
why comparing byte values cannot justify copying pointer provenance.

A [wrapper](../mdtests/representation_wrapper.md) proves the second guarantee
using the callee's ordinary postcondition. In
[another example](../mdtests/representation_facts.md) a proof uses that
equality in a `have` even though its own contract says only `ensures true`.
Another function saves the length, performs the copy, returns the length
and supplies the same guarantee to a caller. A
[pair of calls](../mdtests/representation_chain.md) through a temporary
buffer composes by transitivity. The body can establish the equality
by any checked proof. The function's name, argument order, return
value, and number of statements play no part in that proof.

## Snapshots

`Representation` is an opaque logical type. A theorem can quantify over
snapshots or use them as fields of a `spec enum`. The primitive
`representation(a, lo, hi)` takes an array reference and two `uint64`
bounds. The spelling `representation(a[lo..hi])` abbreviates this call.
An array reference selects the same version point during lowering and
raising. This keeps the following distinction visible in a loop.

- `old(representation(s[0..n]))` selects both the array and the bounds at
  function entry.
- `representation(old(s), 0, i)` selects the entry array and the current
  value of the loop counter.

For a live range, think of a snapshot as an ordered sequence of fragments.
A fragment records whether its byte was initialized and which part of a
stored value it carries. A pointer fragment retains the pointer's allocation
identity, bounds and position in the representation. Forming a snapshot
performs no C loads and grants no access. The array reference contributes its
version, allocation and address. The bounds of the pointer it was formed from
limit accesses through that pointer, not the bytes stored there, so
`d as (uint8*)` and `(d as Pointer) as (uint8*)`
[name one snapshot](../mdtests/representation_ignores_the_cast_that_names_the_bytes.md). An equality by itself supplies
no storage lifetime, range validation or permission to dereference a pointer.

The [byte library](../library/bytes.click) declares three trusted sequence
laws. Empty intervals compare equal. Equal snapshots on the same ordered
bounds have equal corresponding subintervals. Two adjacent equalities with
a shared endpoint join into one. Click checks the bounds and equality
premises at each application. The laws have no converse from numeric byte
equality.

## What an assignment establishes

For a checked store `d[i] = s[i]`, the new destination singleton equals the
source singleton at the load. The two portions of the held destination
range on either side of the store retain their old representations.
These facts use the array version before and after that store. The
[straight-line proof](../mdtests/representation_store.md) also preserves
the source by separating the statement's footprint from the entire observed
range. Separation from a different range cannot justify this step.

The implementation covers directly held unsigned-byte ranges with a
`uint64` subscript. A load can pass through a private byte local whose
address never escapes. Reassigning the local invalidates its saved fragment.
A calculation such as XOR with zero supplies no fragment, even where its
numeric result is provably identical. A later direct load can restore a
fragment that a store overwrote.

## An induction in either direction

Both proofs keep `i <= n` and a snapshot equality between the current
source and the entry source. The third invariant gives the copied interval.

| Proof | Invariant | Step |
| --- | --- | --- |
| [Forward](../mdtests/representation_loop.md) | `representation(d[0..i]) == representation(old(s), 0, i)` | Append the singleton at `i`, then increment. |
| [Backward](../mdtests/representation_loop_backwards.md) | `representation(d[i..n]) == representation(old(s), i, n)` | Decrement, then prepend the singleton at the new `i`. |

Each proof starts with an empty interval. Slice the source equality to the
next byte. Execute the assignment and use separation to preserve the source.
Join the unchanged destination interval and the new singleton. On exit the
loop condition and bounds identify the endpoint, so ordinary equality
closes the postcondition. No rule inspects the loop's direction or body.

A plain `views s[0..n]` requires initialized source bytes, including padding.
The C library may also move unwritten bytes, so it declares
`views uninitialized(source[0..bytes])`. A raw view permits a snapshot
and passing the range to another raw view. It cannot justify a typed load.
This is why the handwritten loops have a stronger precondition.

## Memory effects at a call

An equality is an ordinary fact after a call, for `memcpy` and for any other
function. The call forgets the destination's cells and plants none. The
[decoding laws](representation-decode.md) read a typed value, and whether it was
written, from the equality. External contracts remain reported assumptions,
including the C library's own contract.

An earlier version recognized the shape of `memcpy`'s contract and moved the
source's cells and initialization to the destination. That was removed: a
function with a slightly different contract did not get it, and what it did
could not be written as a proof.

The [memory model](../docs/internals/byte-representation.md) describes
the checks for typed loads, effective type, authority and lifetime.

A function that takes a range as `uninitialized` and returns it so may leave any of
it unwritten. A [weaker contract](../mdtests/representation_weakened_output.md)
can hide where the bytes came from, so callers have no evidence that they are
written.

## Cost checks

- `representation_prefix_step` checks a symbolic induction through a byte
  temporary and two invalid stores with lengths 8, 32, 128 and 512.
- The wrapper, both loops and the straight-line assignment are targets for
  expansion, replay, raise-lower and fact-stability audits.
