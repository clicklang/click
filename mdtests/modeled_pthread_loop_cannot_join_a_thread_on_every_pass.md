# A loop cannot join one thread on every pass

The first pass consumes the completion right for `h`, so the second joins a
thread already joined. `sink` gives up the memory the join returned, which
leaves the completion right as the only thing the body changed.

```c filename=modeled_pthread_loop_cannot_join_a_thread_on_every_pass.c
#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *p) { struct cell *q = p; q->value = 77; return NULL; }
void sink(struct cell *p) { }
int run(struct cell *p) {
    pthread_t h; int i = 0; int rc;
    rc = pthread_create(&h, NULL, worker, p);
    if (rc != 0) return 0;
    while (i < 2) { pthread_join(h, NULL); sink(p); i++; }
    pthread_join(h, NULL); sink(p);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "modeled_pthread_loop_cannot_join_a_thread_on_every_pass.c";
void *worker(void *p) { owns (p as (struct cell *))->value; }
void sink(struct cell *p) { consumes p->value; }
int32 run(struct cell *p) { consumes p->value; ensures result == 0 or result == 1;
} by {
    step(); step(); step(); step(); step(); step();
    if rc == 0 {
        step_until(loop(0).entry);
        loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
        step(); step(); step(); close();
    } else { step(); step(); close(); }
}
```

```expect
fail: loop state join changes resource ownership, live thread completion rights
```
