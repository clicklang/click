# A published resource cannot hold a borrow

`publish` borrows `n` and packs the borrow into what it publishes, so the
borrow would outlive the call. `run` then writes 2, and the reader would still
hold `q->n == 1`. The compiled program returns 2.

```c filename=publication_payload_cannot_hold_a_borrow.c
#include <pthread.h>
#include <stdatomic.h>
struct ch { atomic_int ready; int n; int m; };
void publish(struct ch *q) {
    atomic_store_explicit(&q->ready, 1, memory_order_release);
}
int run(struct ch *q) {
    int flag;
    atomic_init(&q->ready, 0);
    q->n = 1;
    q->m = 0;
    publish(q);
    q->n = 2;
    flag = atomic_load_explicit(&q->ready, memory_order_acquire);
    if (flag != 0) {
        return q->n;
    }
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "publication_payload_cannot_hold_a_borrow.c";
resource P(q: struct ch*) {
    views q->n;
    owns q->m;
    fact q->n == 1;
}
void publish(struct ch* q) {
    consumes publisher(&q->ready, P(q));
    views q->n;
    consumes q->m;
    requires q->n == 1;
} by {
    fold(P(q));
    step();
    step();
    close();
}
int32 run(struct ch* q) {
    consumes q->ready;
    owns q->n;
    consumes q->m;
    requires aligned(&q->ready, 4);
    ensures result == 1;
} by {
    step();
    step(atomic_init, { payload: P(q) });
    step(); step(); step(); step(); step(); step();
    branch {
        true => { unfold(P(q)); step(); close(); }
        false => { }
    }
    step();
    close();
}
```

```expect
fail: the published resource `P` must own everything it describes
```
