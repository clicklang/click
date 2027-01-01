# Two workers increment one counter

This synthetic C11 example uses POSIX threads and a spinlock implemented
with `atomic_exchange`. Run `click verify examples/shared-counter` from the
repository root. The proof assumes Click's modeled pthread runtime and C
atomic exchange on x86-64 Linux. The caller supplies an initialized atomic
flag, an ordinary writable unsigned integer and authority over an empty
population of proof-only tickets for this flag.

`increment_twice` zeros the integer, initializes the lock and lends the
folded `spin` resource to `run_pair`. That call gives the loan a scope.
Both successful launches split the same loan. Neither gives the worker
permission to touch the integer directly. The parent starts both workers
before joining either. It returns zero if creation fails and joins any
worker already started. A return of one means both joins succeeded.

The caller creates two tickets and keeps the authority to change their
number. Each worker borrows one ticket. The invariant owns complementary
quantities of two ordinary resources.

| Flag | State | What the invariant owns besides its atomic cell |
| --- | --- | --- |
| 1 | Free | The payload containing the integer |
| 0 | Locked | One ticket |

An exchange that reads zero and writes zero leaves the worker's ticket
available for the next attempt. An exchange that reads one and writes zero
trades the worker's ticket for the payload. Unfolding the payload provides
exclusive access to the integer. Each worker proves the unsigned addition
against the value at the start of its store. Unlock puts the payload back
and retrieves the ticket.

Once `run_pair` returns, the caller holds both tickets, including any it
never lent. It retires both and proves the population is empty. If the
recovered flag were zero, unfolding the lock would give the caller a
ticket. Observing that unit would prove the population is at least one.
This contradiction establishes `s.c.value == 1` and places the integer
back in the lock on every return.

The proof checks ownership, each protected increment and cleanup on both
creation failures. The retry loop and a join on that worker can wait
forever, so those functions declare `diverges`.

The payload allows any unsigned value. The tickets account for lock
ownership and carry no record of completed increments. Proving a final
value of two on success still requires connecting each worker's increment
to the returned value.

The [mutex counter](../../design/concurrency-probes/mutex_counter.click)
proves the final value by relating it to a count of completed contributions.
Its protected resource also owns the authority to change that count.
A shared spinlock can transfer the memory payload used here. Transferring
a population authority with it would require tracking which participant
can change the count and when a previous observation expires.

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
