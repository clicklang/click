# First use of shares

## Verifier design check

* **Part.** Fast contract linking, borrowing, resource exchange and
  execution. Every proof needs a live participant, one atomic event on
  the selected cell and a restored invariant.
* **Indexes.** A contract marks the resolved binder. The actual
  instance ID selects an invariant loan. Its borrow, scope and share IDs
  select the corresponding ledger entries. The active path carries the
  open parent ID. The ordinary opening records its children by name
  and by ID. The call map selects one child. The closing fold checks
  the entire model, including the other children.
* **Search.** No new search. The proof spells out both scopes and call
  maps. Expansion retains them, and can make the reasoning about the
  returned value explicit.
* **Fact stability.** The contract and the chosen binder determine the
  cell. Facts can justify the argument equality and the closing
  predicate. They cannot confer atomicity or select another loan.
* **Failure.** A missing or stale loan, an ordinary operation, a second
  event or a different cell cannot justify an opening. The usual fold
  must prove the invariant at the end of the event.
* **Scaling.** `shared_opening_uses_current_loan` measures deterministic
  and persistent work at 1, 16, 64 and 256 unrelated loans and earlier
  openings. It also measures the complete sequence separately.

## The experiment

[pulse.c](pulse.c) needs an initialized `atomic_int *` and the default
C11 exchange operation. The first exchange writes one. The second
writes zero and returns its previous value. No thread runtime, globals
or initialization protocol are needed.

Run the following from the repository root.

```console
click verify design/atomic-exchange/exclusive.click
click verify design/atomic-exchange/range.click
click verify design/atomic-exchange/shared.click
click verify design/atomic-exchange/slot.click
```

All four sidecars use the [same library](../../library/c/stdatomic.interface.click).
The bit restriction is the client's. The first three compare the
guarantees of the same C functions.

| Function | [Exclusive](exclusive.click) | [Weaker helper](range.click) | [Shared](shared.click) |
| --- | --- | --- | --- |
| `exchange_bit` | Old value and new contents | Returns a bit | Returns a bit |
| `pulse` calls the helper twice | 1 | 0 or 1 | 0 or 1 |
| `direct_pulse` calls the primitive twice | 1 | 1 | 0 or 1 |
| `interrupted` inserts another pulse | 0 | 0 or 1 | 0 or 1 |

The direct case distinguishes sharing from a weak helper specification.
With ownership, the first exchange determines the answer to the second.
With `shares`, proving either constant must fail. Another useful test
changes the first write to two. With ownership the caller can restore
the bit after the second operation. A shared opening has to restore it
immediately, so the first close fails.

The [native driver](schedules.c) enumerates the six orders of the four
operations that preserve each participant's program order. It checks
both starting values.

```console
cd design/atomic-exchange
cc -std=c11 pulse.c schedules.c -o /tmp/click-pulse
/tmp/click-pulse
```

In order `ABBA`, A sets the bit, B sets it and clears it, and A clears
it. B returns one and A returns zero. In order `AABB` both return one.
The shared proof covers arbitrarily many intervening operations by
starting each opening with a fresh model satisfying the invariant.

## What the loan means

[The contract](shared.click) uses `shares bit(p) as b;`. The share
keeps the folded footprint reserved. It carries no readable projections.
The `with(b)` scope opens at one operation with a fresh model, applies
the contract on the selected child and updates the fields determined
by that child before folding the parent. A sampled result can outlive
the opening. A mutable child cannot.

A synchronous call borrows the exact instance through the ordinary call
partition. The lender recovers the same invariant with fresh fields.
This covers both an owner lending to a helper and a helper lending the
same permission again.

In `interrupted`, the owner uses `with(b) {}` after the last call to
prove that the recovered value is still a bit. The owner may inspect
the folded resource again. During the loan, each participant can open
it only around one exchange.

At contract entry, the ordinary ownership check follows named children
to their underlying bytes. A second share, owner or stable view of
those bytes would conflict with the first input. The check reserves
the bytes without exposing their contents.

An exclusive specification alone cannot justify opening. A library
could meet it by doing a separate load and store. Two callers could both
load one before either stored zero. Only a bundled interface may
mark its input as atomic, and the selected declaration must come from
the projected header.

## Further examples

[slot.click](slot.click) is an exclusive control. A full slot has an
item, an empty slot has none, and replacing an item hands the old one
back. The clauses `consumes v of item(p);` and
`produces result of item(p);` already account for those transfers.
The [nonblocking lock](../spinlock/README.md) shares a related
resource using the cell value directly as the quantity of an ordinary
abstract token.

The [ordered pair](../../mdtests/shared_ordered_model.md) gives a
shared resource its own logical field and relates it to two atomic
cells. A [worker and its parent](../../mdtests/shared_ordered_worker.md)
can update different children of the same loan. The
[two-worker counter](../../examples/shared-counter/README.md) transfers
an ordinary payload containing a population authority.
