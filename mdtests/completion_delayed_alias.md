# Saving the create status preserves a local reached through an alias

The caller stores an alias of `&x` in `d->q` and declares `saved` before
testing the create status. Failure leaves the cell with the parent. On
success the named completion returns it at join. Unfolding the cell must
allow the same read of `x` on either path.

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
    int saved = rc;
    if (saved != 0) return x;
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
    ensures 2 <= result;
} by {
    step();
    step();
    step();
    step();
    step();
    fold(cell(d->q));
    step();
    let { child: pending } = step(pthread_create);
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
    step(pthread_join, { child: pending });
    unfold(cell(&x));
    step();
    close();
}
```

```expect
pass
```
