# A call updates a local a mutex holds in a recursive resource

The mutex protects `cells(h->q, 1)`, whose memory no finite list of ranges
names. `put` still writes `x` through `h->q`: `one` returns 5, so `result == 2`
must fail.

```c filename=recursive.c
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

resource cells(p: int32*, n: int32) {
    if n > 0 {
        owns *p;
        owns cells(p + 1, n - 1);
    }
}

resource pay(p: int32*) {
    field z: int32;
    owns cells(p, 1);
    fact z == 0;
}

verifying "recursive.c";

void put(struct holder* h, int32 v) {
    owns h->q;
    ensures h->q == old(h->q);
    owns access: mutex_use(&h->mu, pay(h->q));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    unfold(cells(h->q, 1));
    step();
    fold(cells(h->q, 1));
    let r = fold(pay(h->q), { z: 0 });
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
    fold(cells(&x + 1, 0));
    fold(cells(&x, 1));
    let i = fold(pay(&x), { z: 0 });
    let { lifetime: l } = step(pthread_mutex_init, { state: i });
    step(put, { access: l });
    step(pthread_mutex_destroy, { lifetime: l });
    unfold(i);
    unfold(cells(&x, 1));
    step();
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
