# Spinlock operations

Run `click verify design/spinlock/spin.click` from the repository root.
The [C implementation](spin.c) uses an initialized C11 `atomic_int`.
The [proof](spin.click) uses one abstract permit per lock address.
The caller supplies that permit and the exclusive atomic cell to
`spin_init` before publication. The flag is one when available.

| Operation | Previous bit | New bit | Permit movement |
| --- | --- | --- | --- |
| `try_lock` succeeds | 1 | 0 | From the invariant to the caller |
| `try_lock` fails | 0 | 0 | None |
| `unlock` | Unknown to the proof | 1 | The caller supplies one to restore the invariant |

The invariant owns as many permits as the bit indicates. Each opening
samples the current bit. The exchange returns that same sample, so
`produces result of permit(p);` gives the caller exactly what it took.
In `try_round_trip`, the success branch proves that the result is one
before calling `unlock`. Calling it again would require a second permit.

## Blocking acquisition

`lock` repeats `try_lock` until the exchange returns one. The function
and the loop both declare `shares spin(p) as s;`. Each attempt borrows
the same loan and samples the flag anew. A failed attempt returns zero
permits, so the loop can retry. On exit the final call returned one,
and the caller gets its permit. Both declarations say `diverges` because
another participant could keep the flag indefinitely.

The single-permit discipline assumes the client supplies one permit
and has no other source for it. The abstract token itself carries no
memory and has no thread identity. This example covers neither access
to protected C data nor worker creation or fairness.

## Verifier design check

The fast contract check visits the selected invariant's own clauses.
The loan identifies the instance. Opening it samples the parent model
once and uses the ordinary field equations to expose its children. The
atomic call selects its child by identity in the recorded opening.
Closing updates the fields bound to that child and checks the full
body. Ordinary unfolding and folding transfer the token quantities.
The [ordered pair](../../mdtests/shared_ordered_cells.md) exercises the
same rule with two cells and no permits.

The loop parser looks up the enclosing binder by name. The loop
declaration uses the same shared access check as the function. The
kernel checks the instance ID and arguments at entry and on each back
edge. A different binder cannot take a shared instance under a new ID.

The final pass can also contain a direct exchange. Restoring its
recorded call entry uses the parent ID to name the sampled model in
the recorded scope. This links the returned quantity to the
final result without making the folded model readable. The check uses
only the points already selected for the leaving pass and the same
scope and instance indexes as an ordinary call. No new search or
lock-specific rule is needed.

The shared-permit fixtures check both exchange outcomes and a missing
release permit. The existing `shared_opening_uses_current_loan` scaling
test varies unrelated loans and earlier operations at 1, 16, 64 and 256.
The companion test varies the number of cells and selects the last one.
Opening and closing scale with the invariant, while selection takes
one indexed lookup.
