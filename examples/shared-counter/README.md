# Two workers increment one counter

This synthetic C11 example uses POSIX threads and a spinlock implemented
with `atomic_exchange`. Run `click verify examples/shared-counter` from the
repository root. The proof assumes Click's modeled pthread runtime and C
atomic exchange on x86-64 Linux. The caller supplies an initialized atomic
flag and an ordinary writable unsigned integer.

`increment_twice` zeros the integer, initializes the lock and lends the
folded `spin` resource to `run_pair`. That call gives the loan a scope.
Both successful launches split the same loan. Neither gives the worker
permission to touch the integer directly. The parent starts both workers
before joining either. It returns zero if creation fails and joins any
worker already started. A return of one means both joins succeeded.

A flag of one means the lock is available and the invariant holds one
`payload`. A successful exchange from one to zero transfers that ordinary
resource to the worker. Unfolding it provides exclusive access to the
integer. Each worker proves the unsigned addition against the value at the
start of its store. Unlock takes the folded payload back. The parent
recovers its folded lock when `run_pair` returns.

The proof checks ownership, the protected increment and the handling of
both creation outcomes. The retry loop and a join on that worker can wait
forever, so those functions declare `diverges`. Each acquisition samples
fresh state. The invariant carries no record of completed increments, so
the proof makes no claim about the final integer.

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
