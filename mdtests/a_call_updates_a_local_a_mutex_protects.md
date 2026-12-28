# A call updates a local a mutex protects

`put` writes `x` under the mutex, through `h->q`. Its contract names no write of
its own: the memory is the mutex's. `one` returns 5, so `result == 2` must fail.

```c filename=locked.c
#include <pthread.h>

struct holder {
    pthread_mutex_t mu;
    int *q;
};

void put(struct holder *h, int v) {
    pthread_mutex_lock(&h->mu);
    *h->q = v;
    pthread_mutex_unlock(&h->mu);
}

int one(struct holder *h) {
    int x = 2;
    h->q = &x;
    pthread_mutex_init(&h->mu, 0);
    put(h, 5);
    pthread_mutex_destroy(&h->mu);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";

resource cell(q: int32*) {
    field v: int32;
    owns *q;
    fact *q == v;
    fact 2 <= v;
}

verifying "locked.c";

void put(struct holder* h, int32 v) {
    owns h->q;
    ensures h->q == old(h->q);
    requires 2 <= v;
    owns access: mutex_use(&h->mu, cell(h->q));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let r = fold(cell(h->q), { v: *h->q });
    step(pthread_mutex_unlock, { access: access, guard: g, state: r });
    step();
    close();
}

int32 one(struct holder* h) {
    owns h->mu;
    owns h->q;
    requires aligned(&h->mu, 8);
    ensures result == 2;
} by {
    step();
    step();
    step();
    let i = fold(cell(&x), { v: 2 });
    let { lifetime: l } = step(pthread_mutex_init, { state: i });
    step(put, { access: l });
    step(pthread_mutex_destroy, { lifetime: l });
    unfold(i);
    step();
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
