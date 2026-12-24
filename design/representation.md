# Object representations in Click contracts

## Design check

- **Part** — Fast. Surface lowering, call application, memory and explicit
  proof steps. C supports direct forwarding and initialized byte loops.
  Slice and join operate on the selected representation interval. General sequence operations remain proposed.
- **Why this part** — An expanded proof must still know what a call promises
  and which value a store preserves. No search is needed to select the source.
- **Fast** — Resolve each range against the contract's exact input ranges
  once. Carry the selected clause indices into the call. Read entry cells
  by block and offset interval, the destination declaration by block and
  initialization by the selected range. Index proof observations by memory
  version and range. See [cost checks](#cost-checks) for growth tests.
- **Slow** — No new search or search budget. Expansion preserves the written
  range invariant. The kernel applies slice and join directly. Explicit proof syntax for these steps remains proposed.
- **Fact-stable** — Operands, memory versions and C operations determine
  terms. Facts may discharge extent, separation and access obligations.
  Numeric equality never chooses a different representation.
- **Failure** — Distinguish missing coverage, an unsupported copy shape,
  an unavailable numeric byte and an incomplete pointer at the attempted
  load. Report the offending range or load.

## Start with a wrapper

The [implemented subset](../docs/internals/byte-representation.md#the-representation-copy-effect)
lowers the whole postcondition into a pair of ranges on the contract.
An ordinary body proves it by substituting parameters into the guarantee
of one direct call. The check runs even when ownership is returned unchanged.
Both the full verifier and the caller-only environment use that same pair.
The more general snapshot terms and automatic numeric projection described
below remain design goals.

Any direct function can promise the same copy as the C library. The first test is a local
wrapper around `memcpy`. Check its body, then check a caller that copies a
pointer through the wrapper and reads through the result. Replace the
wrapper's guarantee with just `bytes::equal`. The caller must lose the
ability to recover that pointer from the contract.

Use this positive case with the wrapper checked separately. Its contract
views the source, owns the initially unwritten destination and promises the
representation equality below. The caller must succeed using only that
contract, even with the body hidden.

```c
#include <string.h>

void copy(size_t n, const unsigned char *s, unsigned char *d) {
    memcpy(d, s, n);
}

int example(void) {
    int x = 42;
    int *p = &x, *q;
    copy(sizeof(p), (const unsigned char *)(void *)&p, (unsigned char *)(void *)&q);
    return *q;
}
```

Current surface syntax for the [C interface](../library/c/string.interface.click):

```click
uint8* memcpy(uint8 destination[], const uint8 source[], uint64 bytes) {
    views source[0..bytes];
    owns uninitialized(destination[0..bytes]);
    ensures result == destination;
    ensures representation(destination[0..bytes])
         == old(representation(source[0..bytes]));
    ensures bytes::equal(destination, 0u64, old(source), 0u64, bytes);
}
```

The last line keeps the numeric guarantee available to existing clients. The body of a verified function
must establish it independently. An external declaration contributes a
reported assumption, just like any other external contract. Giving a
no-op body that postcondition must fail for arbitrary disjoint inputs.
The postcondition supplies no right to write.

Start with a single unconditional equality between a writable final byte
range and a viewed entry byte range of the same length. Require the
ordinary disjoint resources, unique coverage and unchanged source. Allow
either order of the equality and any parameter order. Reject unsupported
effect shapes explicitly. Defer overlapping ranges, conditional copies and
multiple outputs. Changing the C++ interface requires a separate review of
object lifetime and its resource clauses.

## What the value means

`representation(r)` is a logical snapshot of the storage in a half-open byte
range. Its argument denotes places, so forming it does not execute a C load
of each byte. Require a live, covered range with checked bounds in the
selected state. The empty snapshot is unique. Zero length transfers nothing
and leaves the call's ordinary pointer obligations intact. `old` captures
both the range and its contents at entry.

Model the snapshot as a sequence, without eagerly enumerating it. Each
position records initialization and, where present, the part of the stored
value needed to reconstruct it. For example, byte 3 of a pointer carries
the pointer value and position 3. The pointer includes its allocation
identity and selected bounds. Keep the information carried by a
[packed pointer word](pointer-integer-representations.md) too. Two copies
of the same value can share this information across different storage
locations. Do not include the address of the slot holding the pointer.

The builtin takes a storage range, never a list of `uint8` expressions.
Two equal numeric reads do not imply that their storage locations or
memory versions are interchangeable. This distinction also prevents a
rewrite inside `representation` from changing an origin by congruence.

Distinguish three cases:

| Storage | What a copy preserves | What can be observed |
| --- | --- | --- |
| Plain initialized integer bytes | Target byte values | Ordinary numeric equality where the byte view exists |
| Pointer or word with retained pointer information | Ordered fragments of the complete value, including its origin | A compatible complete load can recover the value. Numeric observations of a word still project only its number. |
| Unwritten storage or unobservable padding | Absence of an initialized observation | No numeric value or initialized typed load follows |

An unknown initialization state stays unknown. Losing precision must never
turn an unknown byte into a known unwritten byte or a readable value.
Snapshot equality is ordinary equality at this separate logical type.
Initially expose only formation, equality and range reasoning. No conversion
from a sequence of numbers, ordering, or C runtime type is needed.

### The direction of inference matters

[Byte equality](../library/bytes.click) quantifies over `uint8` values.
The [comparison contract](../library/c/string.interface.click) already
establishes it after a successful `memcmp` on admissible inputs. Even if the
numbers are unknown, learning they are equal tells us nothing about which
pointer supplied them. See [C model differences](../docs/concepts/c-model-differences.md)
for an adjacent-array example that requires no invalid dereference.

From equal representations, transport initialization and derive equal
numeric observations **where those observations are defined**. Provide a
range projection to the existing `bytes::equal` for numerically readable
ranges, including symbolic lengths. Keep existing byte-only clients green.
Do not obtain a numeric read of padding by instantiating a universal equality.
Before removing the old postcondition, audit its clients for this distinction.
A numeric-only proof can never recover a missing fragment. In particular,
a proof that a calculation returns the same integer cannot revive an origin
discarded by that calculation.

Equality also carries no lifetime, access rights, declared type or alignment
of the destination. Check those at use. Restoring a saved representation
after `free` cannot revive its allocation. Keep the current effective-type
restrictions and [documented limits](effective-types.md).

## First implementation boundary

1. Introduce the snapshot term, its equality, printing and lowering together.
   Keep each observation tied to its memory version. Never use ordinary
   integer congruence to substitute a numeric expression for a storage
   location. Check that surface terms round-trip through expansion and replay.
2. Compile the supported postcondition to a range transfer for **callers**.
   Match the source view and destination ownership by exact lowered ranges.
   Store the selected input indices and argument expressions in the summary.
   Replace the first-view lookup in `representation_copy_initialization` and
   the fixed argument positions in `RepresentationCopyEffect`. Test a second
   view preceding the source and a count parameter in first position.
3. Use the same transition for assumed and proved contracts. Capture entry
   storage before invalidating the destination. Transfer initialization and
   complete compatible cells with the existing checked copy machinery in
   [functions.rs](../src/kernel/functions.rs). Preserve untouched storage.
   A partial overwrite invalidates a previously known destination pointer.
   Keep the current refusals for possibly unwritten sources with inexact
   ranges or unsupported destinations, and for invalid Boolean writes.
4. In a body proof, establish the postcondition from actual stores or a
   callee's guarantee. A wrapper forwards the callee's equality by identifying
   entry and exit versions through unchanged ranges. A symbolic range fact
   may survive even where Click cannot materialize typed cells. Initially
   materialize only complete aligned cells at exact offsets and lengths as
   [today](../docs/internals/byte-representation.md). A missing cell gives
   no typed load. Never apply the function's own summary to its final state
   to prove that summary.
5. Migrate the C interface and remove `is_recognized_representation_copy_block`
   in [verification.rs](../src/surface/verification.rs). Retain normal library
   selection and C argument conversion. Verify the positive and negative
   wrapper tests, a same-named unrelated function, existing initialization,
   padding, scalar and pointer round trips, and the assumption report. Run
   verification, expansion, replay and audit before retiring the old path.

**Stop here for the first change.** This removes the dependency on a library
declaration without making arbitrary C reads of pointer bytes legal.

## Second proof target: a handwritten loop

[The implemented proof](../docs/internals/byte-representation.md#handwritten-byte-loops)
uses `requires initialized(src[0..n]);` and checks one symbolic iteration
at contract closing. The invariant supplies the interval to establish,
preserve and use on exit. A forward copy uses `[0..i]` and a backwards
copy uses `[i..n]`. The same slice, frame and adjacent join rules cover
both directions. The induction takes the guard, assignments and stores
from the lowered program. It does not select a copying algorithm.

The source precondition is stronger than libc's. A view alone can cover
unwritten bytes in a representation copy. The loop requires initialization
across the whole span, checked from storage metadata. This admits complete
live pointer values without requiring a numeric read. The verifier refuses
a loop over unwritten bytes, including uninitialized padding.

```c
void copy(unsigned char *dst, const unsigned char *src, size_t n) {
    for (size_t i = 0; i < n; ++i)
        dst[i] = src[i];
}
```

Under disjoint ownership and a stable source view the supported invariant is

```click
loop {
    decreases n - i;
    invariant i <= n;
    invariant representation(dst[0..i]) == representation(src[0..i]);
}
```

At entry both prefixes are empty. At the head with `i < n`, the load
produces the source fragment at `i`. Direct assignment, including through
an unchanged `unsigned char` temporary, stores that fragment at `dst[i]`.
The frame preserves the previous prefix and the source. Join the prefix
with the singleton. The guard makes `i + 1` representable and decreases the
measure. At exit `i == n`, and source stability supplies the entry snapshot.

After three iterations through an eight-byte pointer, the prefix equality is
true and a load of the destination pointer still fails. The final load
requires all eight positions in order from one compatible value. Reject
swapped, duplicated, missing or incompatible fragments. If an intermediate
store loses a fragment, a later proof of numeric equality cannot repair it.

An execution value can carry a fragment through a temporary while a
specification read of its number remains unavailable. Refuse unsupported
numeric operations on opaque fragments. Initially decline to prove
representation preservation for `s[i] ^ 0`, table lookups and skipped equal
stores. A later rule for a specific C operation would need independent
compiler evidence and an explicit semantics, including integer promotions.
The current probes establish only observed results.

### Explicit proof steps

The following is proposed user-facing syntax for the internal rules, with `d` and `s` denoting byte spans in
the same program state. The arguments identify every endpoint.

```click
representation_slice(d, s, lo, hi, a, b);
representation_join(d, s, lo, mid, hi);
```

Slice selects equality on `[lo..hi]` and checked bounds
`lo <= a <= b <= hi`, yielding equality on `[a..b]`. Join selects equalities
on `[lo..mid]` and `[mid..hi]` with the same respective versions and
checked endpoint order. For the loop use `representation_join(dst, src, 0u64, i, i + 1u64)`
after framing the prefix to the post-store state. These are local rules on
explicit premises. Use the existing frame proof for changed versions or
require explicit frame evidence. Never search backwards for a matching
snapshot. Expansion must emit the selected steps including frame evidence.

## Cost checks

Store a symbolic prefix as one range fact. Select exact premises by their
lowered proposition keys. Query the entry cell index only on the named
interval. Bound transfer work by the affected cells and initialization
intervals plus indexing. Skip empty spans directly. For single-byte stores
update only the intersected cell and retain the fragment locally. Recover a
pointer with at most eight indexed byte positions on LP64. Keep branch
updates persistent. Do not walk histories, alias classes or all prior writes.

Add deterministic work tests using `instrumentation::measure_deterministic_work`:

- `representation_call_selected_ranges` varies unrelated blocks, views and
  same-block cells outside the span over 8, 32, 128 and 512, including misses.
- `representation_copy_span` varies complete cells transferred over 4, 8,
  16, 32 and 64. Include partial endpoints and sparse ranges.
- `representation_prefix_step` measures the whole symbolic loop with counts
  of 8, 32, 128 and 512 for a direct copy through a temporary, a missing
  store and an overwrite. The induction stores no history. If individual
  fragment updates are added, measure each step after unrelated stores too.

Run the fact-stability audit before and after implementing lowering. Keep
existing scan boundaries unchanged. The [verifier design](../docs/internals/verifier-design.md)
and [raise-lower principle](../docs/internals/raise-lower-principle.md) apply
to each new term and proof step.
