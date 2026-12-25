# A worker updates a local it reaches through a pointer

`id` only promises that its result equals `&x`. The worker stores 5 through that
pointer, so after the join `run` returns 5, or 9 when the create failed.
`result == 2` must fail.

```c filename=worker.c
#include <pthread.h>
#include <stddef.h>

struct holder {
    int *q;
};

int *id(int *p);

void *worker(void *p) {
    struct holder *d = p;
    *d->q = 5;
    return NULL;
}

int run(struct holder *d) {
    int x = 2;
    pthread_t h;
    d->q = id(&x);
    int rc = pthread_create(&h, NULL, worker, d);
    if (rc != 0) return 9;
    pthread_join(h, NULL);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "worker.c";

resource cell(q: int32*) {
    owns *q;
    fact 2 <= *q;
}

extern int32* id(int32* p) {
    ensures result == p;
}

void *worker(void *p) {
    owns cell((p as (struct holder *))->q);
    views (p as (struct holder *))->q;
} by {
    step();
    step();
    unfold(cell(d->q));
    step();
    fold(cell(d->q));
    step();
    close();
}

int32 run(struct holder *d) {
    owns d->q;
    ensures result == 2 or result == 9;
} by {
    step();
    step();
    step();
    step();
    step();
    fold(cell(d->q));
    step();
    step();
    step();
    branch {
        true => {
            unfold(cell(&x));
            step();
            close();
        }
        false => {}
    }
    step();
    unfold(cell(&x));
    step();
    close();
}
```

```expect
fail: `ensures result == 2 or result == 9` failed
```
