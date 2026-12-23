# A mutex may protect a resource that owns its memory

`cell(p->q)` owns the cell, so nothing outside the mutex can write or free it
before `run` destroys the mutex and gets `state(p)` back.

```c filename=a_mutex_may_protect_a_resource_that_owns_its_memory.c
#include <pthread.h>
#include <stddef.h>

struct box { pthread_mutex_t mu; int *q; };

int get(struct box *p) {
    int r;
    pthread_mutex_lock(&p->mu);
    r = *p->q;
    pthread_mutex_unlock(&p->mu);
    return r;
}

int run(struct box *p, int *first) {
    p->q = first;
    pthread_mutex_init(&p->mu, NULL);
    int r = get(p);
    pthread_mutex_destroy(&p->mu);
    return r;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_mutex_may_protect_a_resource_that_owns_its_memory.c";

resource cell(q: int32*) {
    owns *q;
}

resource state(p: struct box*) {
    field current: int32*;
    owns p->q;
    owns cell(p->q);
    fact p->q == current;
}

int32 get(struct box* p) {
    owns access: mutex_use(&p->mu, state(p));
} by {
    step();
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    unfold(cell(p->q));
    step();
    fold(cell(p->q));
    let next = fold(state(p), { current: p->q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step();
    close();
}

int32 run(struct box* p, int32* first) {
    requires aligned(&p->mu, 8);
    consumes p->mu;
    owns p->q;
    consumes cell(first);
} by {
    step();
    let initial = fold(state(p), { current: first });
    let { lifetime: life } = step(pthread_mutex_init, { state: initial });
    step();
    step(get, { access: life });
    step();
    step(pthread_mutex_destroy, { lifetime: life });
    unfold(initial);
    step();
    close();
}
```

```expect
pass
```
