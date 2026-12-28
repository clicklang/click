# A lent borrow may not be swapped into a mutex

`swap` returns the `holder(slot)` it was given with another borrow in it, and
leaves the borrow of `y` in the mutex. `install` only borrows `y`, so `run` still
owns it, frees it, and `get` would read freed memory.

```c filename=a_lent_borrow_may_not_be_swapped_into_a_mutex.c
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>

struct box { pthread_mutex_t mu; int *q; };

void swap(struct box *p, int **slot) {
    int *old;
    pthread_mutex_lock(&p->mu);
    old = p->q;
    p->q = *slot;
    *slot = old;
    pthread_mutex_unlock(&p->mu);
}

void drop(int **slot) {}

int get(struct box *p) {
    int r;
    pthread_mutex_lock(&p->mu);
    r = *p->q;
    pthread_mutex_unlock(&p->mu);
    return r;
}

void install(struct box *p, int **slot, int *y) {
    *slot = y;
    swap(p, slot);
    drop(slot);
}

int run(struct box *p, int **slot, int *y) {
    *y = 42;
    install(p, slot, y);
    free(y);
    return get(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_lent_borrow_may_not_be_swapped_into_a_mutex.c";

resource reader(q: int32*) {
    views *q;
}

resource state(p: struct box*) {
    field current: int32*;
    owns p->q;
    owns reader(p->q);
    fact p->q == current;
}

resource holder(slot: int32**) {
    owns slot[0];
    owns reader(slot[0]);
}

void swap(struct box* p, int32** slot) {
    owns access: mutex_use(&p->mu, state(p));
    owns holder(slot);
} by {
    step();
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    unfold(holder(slot));
    step();
    step();
    step();
    fold(holder(slot));
    let next = fold(state(p), { current: p->q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step_until(function.exit);
    close();
}

void drop(int32** slot) {
    consumes holder(slot);
} by {
    step_until(function.exit);
    close();
}

int32 get(struct box* p) {
    owns access: mutex_use(&p->mu, state(p));
} by {
    step();
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    unfold(reader(p->q));
    step();
    fold(reader(p->q));
    let next = fold(state(p), { current: p->q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step();
    close();
}

void install(struct box* p, int32** slot, int32* y) {
    requires separate(memory(y[0..1]), memory(slot[0..1]));
    requires separate(memory(y[0..1]), memory(p->mu));
    requires separate(memory(slot[0..1]), memory(p->mu));
    requires separate(memory(y[0..1]), memory(p->q));
    requires separate(memory(slot[0..1]), memory(p->q));
    owns access: mutex_use(&p->mu, state(p));
    consumes slot[0];
    views *y;
} by {
    step();
    fold(reader(y));
    fold(holder(slot));
    step(swap, { access: access });
    step();
    step_until(function.exit);
    close();
}

int32 run(struct box* p, int32** slot, int32* y) {
    requires separate(memory(y[0..1]), memory(slot[0..1]));
    requires separate(memory(y[0..1]), memory(p->mu));
    requires separate(memory(slot[0..1]), memory(p->mu));
    requires separate(memory(y[0..1]), memory(p->q));
    requires separate(memory(slot[0..1]), memory(p->q));
    owns access: mutex_use(&p->mu, state(p));
    consumes slot[0];
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step(install, { access: access });
    step();
    step(get, { access: access });
    step();
    close();
}
```

```expect
fail: a resource inside it has a `views`
```
