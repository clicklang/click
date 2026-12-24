# A release store that publishes the guard cells drops the iterated fact

`run` forms `cells` while `occ[0] == 1`, so the clause holds no element, and
then publishes the guard cell. The worker that receives it stores 0 and returns
the cell at the join. If the fact outlived the release store, `run` could take
out `data[0]`, which it never owned. The accepted program, where `data` is its
own local, is
`mdtests/publishing_a_cell_a_worker_clears_and_returns.md`.

```c filename=iterated_ownership_is_dropped_by_publishing_its_guards.c
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
struct channel { atomic_int ready; int occ[1]; int done; };
void *consumer(void *argument) {
    struct channel *c = argument;
    c->done = 0;
    if (atomic_load_explicit(&c->ready, memory_order_acquire) == 0) {
        return NULL;
    }
    c->occ[0] = 0;
    c->done = 1;
    return NULL;
}
void run(struct channel *c, int *data) {
    pthread_t thread;
    int got;
    atomic_init(&c->ready, 0);
    if (pthread_create(&thread, NULL, consumer, c) != 0) return;
    c->occ[0] = 1;
    atomic_store_explicit(&c->ready, 1, memory_order_release);
    pthread_join(thread, NULL);
    got = c->done;
    if (got != 0) {
        data[0] = 7;
    }
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
resource cells(data: int32*, occ: int32*) {
    owns occ[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if occ[k] == 0 {
            owns data[k..k + 1];
        }
    }
}
resource payload(occ: int32*) {
    owns occ[0..1];
    fact occ[0] == 1;
}
resource cleared(occ: int32*, got: int32) {
    if got != 0 {
        owns occ[0..1];
        fact occ[0] == 0;
    }
}
verifying "iterated_ownership_is_dropped_by_publishing_its_guards.c";
void* consumer(void* argument) {
    owns (argument as (struct channel *))->done;
    consumes subscriber(&(argument as (struct channel *))->ready, payload((argument as (struct channel *))->occ));
    produces cleared((argument as (struct channel *))->occ, (argument as (struct channel *))->done);
    ensures result == 0;
    ensures (argument as (struct channel *))->done == 0 or (argument as (struct channel *))->done == 1;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => {
            fold(cleared(c->occ, c->done));
            step();
            close();
        }
        false => {}
    }
    unfold(payload(c->occ));
    step();
    step();
    fold(cleared(c->occ, c->done));
    step();
    close();
}
void run(struct channel* c, int32* data) {
    consumes c->done;
    consumes c->ready;
    consumes c->occ[0..1];
    requires aligned(&c->ready, 4);
} by {
    step();
    step();
    step(atomic_init, { payload: payload(c->occ) });
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    step();
    have forall (k: int32) { 0 <= k and k < 1 implies c->occ[k] == 1 } by {
        intro() { intro() { have k == 0; rewrite(k, 0); close(); } }
    }
    fold(cells(data, c->occ)[..]);
    fold(payload(c->occ));
    step();
    step();
    step();
    branch {
        true => {
            unfold(cleared(c->occ, got));
            unfold(cells(data, c->occ)[0]);
            step();
        }
        false => {}
    }
    step();
    close();
}
```

```expect
fail: the selected iterated ownership fact is not held
```
