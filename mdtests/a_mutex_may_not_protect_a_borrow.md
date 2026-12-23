# A mutex may not protect a borrow

`put` gives `loan(q)` back, but it can also keep a copy of that borrow in the
protected `state(p)`, and its contract does not say so. `run` drops the loan and
frees `y`, and `get` would read freed memory.

```c filename=a_mutex_may_not_protect_a_borrow.c
#include <pthread.h>
#include <stddef.h>
#include <stdlib.h>

struct box { pthread_mutex_t mu; int *q; };

void lend(int *q) {}
void drop(int *q) {}

void put(struct box *p, int *q) {
    pthread_mutex_lock(&p->mu);
    p->q = q;
    pthread_mutex_unlock(&p->mu);
}

int get(struct box *p) {
    int r;
    pthread_mutex_lock(&p->mu);
    r = *p->q;
    pthread_mutex_unlock(&p->mu);
    return r;
}

int run(struct box *p, int *first, int *y) {
    *y = 42;
    p->q = first;
    pthread_mutex_init(&p->mu, NULL);
    lend(y);
    put(p, y);
    drop(y);
    free(y);
    int r = get(p);
    pthread_mutex_destroy(&p->mu);
    return r;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_mutex_may_not_protect_a_borrow.c";

resource reader(q: int32*) {
    views *q;
}

resource state(p: struct box*) {
    field current: int32*;
    owns p->q;
    owns reader(p->q);
    fact p->q == current;
}

resource loan(q: int32*) {
    views *q;
}

void lend(int32* q) {
    views *q as input;
    produces loan(q) from input;
} by {
    fold(loan(q));
    step_until(function.exit);
    close();
}

void drop(int32* q) {
    consumes loan(q);
} by {
    step_until(function.exit);
    close();
}

void put(struct box* p, int32* q) {
    owns access: mutex_use(&p->mu, state(p));
    owns loan(q);
} by {
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    unfold(loan(q));
    step();
    fold(reader(q));
    fold(loan(q));
    let next = fold(state(p), { current: q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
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

int32 run(struct box* p, int32* first, int32* y) {
    requires separate(memory(y[0..1]), memory(p->mu));
    requires separate(memory(y[0..1]), memory(p->q));
    requires separate(memory(y[0..1]), memory(first[0..1]));
    requires aligned(&p->mu, 8);
    consumes p->mu;
    consumes p->q;
    consumes reader(first);
    consumes *y;
    consumes allocation(y, 4);
} by {
    step();
    step();
    let initial = fold(state(p), { current: first });
    let { lifetime: life } = step(pthread_mutex_init, { state: initial });
    step();
    step(put, { access: life });
    step();
    step();
    step();
    step(get, { access: life });
    step();
    step(pthread_mutex_destroy, { lifetime: life });
    step();
    close();
}
```

```expect
fail: the resource a mutex protects must own everything it describes
```
