# A launch helper withholds the worker's output until collection

Successful launch puts the cell in the worker's frame. Reading the value
before the join would race with its write, even if the caller knows which
right it must collect.

```c filename=completion_helper_early_read.c
#include <pthread.h>
struct cell { int value; };
void *worker(void *p) {
    struct cell *q = p;
    q->value = 17;
    return 0;
}
int launch(void *p, pthread_t *out) {
    return pthread_create(out, 0, worker, p);
}
int run(struct cell *p) {
    pthread_t h;
    if (launch(p, &h) != 0) return 0;
    int v = p->value;
    pthread_join(h, 0);
    return v;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_helper_early_read.c";

void *worker(void *p) {
    owns (p as (struct cell *))->value;
    ensures (p as (struct cell *))->value == 17;
}

int launch(void *p, pthread_t *out) {
    if result == 0 {
        produces pending: completion(*out, worker(p));
    }
} by {
    step(); step(); close();
}
int run(struct cell *p) {
    owns p->value;
} by {
    step();
    let { pending: job } = step(launch);
    branch { true => { step(); close(); } false => {} }
    step();
    step();
}
```

```expect
fail: missing resource fact
```
