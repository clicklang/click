# Two workers increment one counter

This synthetic C11 example uses POSIX threads and a spinlock implemented
with `atomic_exchange`. Run `click verify examples/shared-counter` from the
repository root. The proof assumes Click's modeled pthread runtime and C
atomic exchange on x86-64 Linux. The caller supplies an initialized atomic
flag, an ordinary writable unsigned integer and authority over an empty
population of proof-only tickets for the flag. It also supplies authority
over an empty population of increment credits for the integer.

`increment_twice` zeros the integer and initializes the flag. `run_pair`
creates two tickets and two credits, folds the lock and lends it to two
workers. Both launches precede either join. A failed launch leaves its
ticket and credit in the parent. If only the second launch fails the
parent joins the first worker before returning zero.

## Why the flag returns to one

The parent retains authority over the tickets. Each worker borrows one
ticket, trades it for the payload when its exchange reads one, and
retrieves it on release. An exchange that reads zero leaves the worker
its ticket for the next attempt.

| Flag | State | What the invariant owns besides its atomic cell |
| --- | --- | --- |
| 1 | Free | The payload containing the integer and credit authority |
| 0 | Locked | One ticket |

After all successful launches have been joined, the parent holds both
tickets. It destroys them. A zero flag would now yield a ticket from an
empty population, so the flag is one and the payload is available.

## Why the value is two on success

The payload relates the stored value to the number of unspent credits.
The only possible pairs are `(0, 2)`, `(1, 1)` and `(2, 0)`. A worker
arrives with one credit. After acquiring the lock it can observe that at
least one credit remains, so the integer is either zero or one. It spends
the credit, increments the integer and proves the relation again before
unlocking. Neither worker assumes it goes first.

Each join accounts for the worker's one checked spend. On success no
credits remain, so unfolding the payload establishes `counter->value ==
2u32`. After a failed launch the value is zero or one, and the parent
retires the unused credits. It returns the atomic cell, the integer and
both empty populations on all paths. The retry loop and a join on a
worker can wait forever, so those functions declare `diverges`.

## Native check

On Linux, run these commands in this directory with a linker supporting
`--wrap`. The test uses real pthreads, holds both workers at the start of
the successful run, and injects failure on each launch in turn. It checks
the final integer, the released flag and the number of joins.

```sh
cc -std=c11 -O2 -Wall -Wextra -Werror -pthread test.c \
    -Wl,--wrap=pthread_create,--wrap=pthread_join -o /tmp/shared-counter-test
timeout 30s /tmp/shared-counter-test
```

| Launch outcome | Return | Joins | Observed value |
| --- | --- | --- | --- |
| Both succeed | 1 | 2 | 2 |
| First fails | 0 | 0 | 0 |
| Second fails | 0 | 1 | 1 |
