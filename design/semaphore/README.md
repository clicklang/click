# Counting semaphore

The [C11 example](count.c) uses a single initialized `atomic_int`.
The [Click proof](count.click) relies only on the bundled
`atomic_exchange` contract. The counter and its permits are ordinary
resources. No semaphore operation is trusted.

## Protocol

Before publication, call `count_init(p, n)` with an available count from
zero through `INT_MAX - 1`. The stored value is the available count plus
one. Zero marks an update in progress. This lets a participant claim the
counter by exchanging zero for its previous value. A participant that
reads zero leaves it alone and reports failure. Only the participant
that obtained a positive value writes the updated encoding back.

| Encoded value obtained | Try wait | Try post |
| --- | --- | --- |
| 0 | Busy, fail | Busy, fail |
| 1 | Empty, restore 1 and fail | Store 2 |
| 2 through `INT_MAX - 1` | Store one less | Store one more |
| `INT_MAX` | Store one less | Full, restore the original value and fail |

Both try operations return one on success and zero on failure. Failure
can mean contention even when the count would allow the operation.
`count_wait` and `count_post` spin until success. A stalled updater can
block everyone. The maximum is fixed by the encoding, not by the
initial count.

## What Click proves

The invariant owns one abstract permit per encoded unit. Initialization
therefore takes **n + 1** permits. The extra unit covers the offset.
For example, initializing with two available permits stores three.
Two successful waits leave one stored unit. A third wait encountering
that value must put it back and return zero.

A successful wait transfers one permit out. A post requires one permit
from the caller. The try-post contract returns `1 - result` permits,
so a failed attempt retains the unit needed for the next loop iteration.
The example client acquires two units before returning either. A client
starting with an empty semaphore needs a separate source of permits
to post. The initial supply and any external supply are client assumptions.

Each `with` opens a fresh sample. In particular, the proof of
`put_count` cannot assume that the cell still holds zero. It requires
the caller to fund the entire replacement value. The proof establishes
the public permit transfers and arithmetic safety. It does not prove
that every intermediate value follows the protocol across threads,
that the implementation is linearizable, or that a waiting thread makes
progress. The private helpers must stay internal. The permits carry
no protected memory.

## Checks

From the repository root, run the proof and the separate native test.

```sh
click verify design/semaphore/count.click
cc -std=c11 -O2 -pthread design/semaphore/test.c -o /tmp/count-test
/tmp/count-test
```

The native test checks the empty and full boundaries, drains and
replenishes three permits, then runs eight threads through 10,000
wait/post pairs each. It checks the occupancy bound and drains the
counter again after joining.
