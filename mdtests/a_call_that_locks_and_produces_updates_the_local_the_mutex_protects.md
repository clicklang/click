# A call that locks and produces updates the local the mutex protects

`put` writes `x` under the mutex and hands `y` back. `one` returns 5, so
`result == 2`, the value of `x` before the call, must fail.

```c filename=both.c
#include <pthread.h>

struct holder {
    pthread_mutex_t mu;
    int *q;
};

void take(int *o);
void give(int *o);

void put(struct holder *h, int v, int *o) {
    pthread_mutex_lock(&h->mu);
    *h->q = v;
    pthread_mutex_unlock(&h->mu);
    give(o);
}

int one(struct holder *h) {
    int x = 2;
    int y = 3;
    h->q = &x;
    take(&y);
    pthread_mutex_init(&h->mu, 0);
    put(h, 5, &y);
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

verifying "both.c";

extern void take(int32* o) {
    consumes *o;
}

extern void give(int32* o) {
    produces *o;
    ensures *o == 7;
}

void put(struct holder* h, int32 v, int32* o) {
    owns h->q;
    ensures h->q == old(h->q);
    requires 2 <= v;
    requires separate(memory(o[0..1]), memory(h->q));
    produces *o;
    ensures *o == 7;
    owns access: mutex_use(&h->mu, cell(h->q));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let r = fold(cell(h->q), { v: *h->q });
    step(pthread_mutex_unlock, { access: access, guard: g, state: r });
    step();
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
