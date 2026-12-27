# A mutex does not make the bytes it protects written

`cell` says that `x` may be unwritten. Nobody writes it, so `one` may not read it
once the mutex gives it back.

```c filename=locked.c
#include <pthread.h>

struct holder {
    pthread_mutex_t mu;
    int *q;
};

void put(struct holder *h) {
    pthread_mutex_lock(&h->mu);
    pthread_mutex_unlock(&h->mu);
}

int one(struct holder *h) {
    int x;
    h->q = &x;
    pthread_mutex_init(&h->mu, 0);
    put(h);
    pthread_mutex_destroy(&h->mu);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";

resource cell(q: int32*) {
    field v: int32;
    owns uninitialized(*q);
    fact v == 1;
}

verifying "locked.c";

void put(struct holder* h) {
    owns h->q;
    ensures h->q == old(h->q);
    owns access: mutex_use(&h->mu, cell(h->q));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    let r = fold(cell(h->q), { v: 1 });
    step(pthread_mutex_unlock, { access: access, guard: g, state: r });
    step();
    close();
}

int32 one(struct holder* h) {
    owns h->mu;
    owns h->q;
    requires aligned(&h->mu, 8);
    ensures result == result;
} by {
    step();
    step();
    let i = fold(cell(&x), { v: 1 });
    let { lifetime: l } = step(pthread_mutex_init, { state: i });
    step(put, { access: l });
    step(pthread_mutex_destroy, { lifetime: l });
    unfold(i);
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
