# A joined worker may replace a block named by a witness

The worker owned the resource until the join, so it may have freed the block and stored
another one.

```c filename=t.c
#include <pthread.h>
struct box { int *p; };
void *worker(void *a) { return 0; }
int f(struct box *b) {
    int *x = b->p;
    pthread_t t;
    if (pthread_create(&t, 0, worker, b) != 0) return 0;
    pthread_join(t, 0);
    return x == 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}
void* worker(void* a) {
    owns bx((a as (struct box*)));
} by {
    step();
    close();
}
int32 f(struct box* b) {
    owns bx(b);
    ensures 0 == 0;
} by {
    let { q: q0 } = unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    step();
    branch {
        true => { step(); close(); }
        false => { }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
