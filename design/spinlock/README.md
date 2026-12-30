# Nonblocking spinlock operations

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

The single-permit discipline assumes the client supplies one permit
and has no other source for it. The abstract token itself carries no
memory and has no thread identity. This example covers neither access
to protected C data nor a blocking retry loop, worker creation or fairness.

## Verifier design check

The fast contract check visits the selected invariant's own clauses.
Only token clauses pass the additional check. The existing footprint
analysis checks their access mode and memory independence. The loan
still uses the instance ID, and one atomic operation still selects the
child. Ordinary unfolding and folding transfer the token quantities.
No new proof search, lowering rule or runtime lock operation is needed.

The shared-permit fixtures check both exchange outcomes and a missing
release permit. The existing `shared_opening_uses_current_loan` scaling
test varies unrelated loans and earlier operations at 1, 16, 64 and 256.
