# A loop may create and join a thread on every pass

Each pass joins the thread it created, so it returns the completion rights the
loop head holds.

```c filename=modeled_pthread_loop_may_create_and_join_on_every_pass.c
#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *p) { struct cell *q = p; q->value = 77; return NULL; }
void sink(struct cell *p) { }
int run(struct cell *p, int n) {
    pthread_t h; int i = 0; int rc;
    rc = pthread_create(&h, NULL, worker, p);
    if (rc != 0) return 0;
    pthread_join(h, NULL);
    while (i < n) { rc = pthread_create(&h, NULL, worker, p); if (rc != 0) return 0; pthread_join(h, NULL); i++; }
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "modeled_pthread_loop_may_create_and_join_on_every_pass.c";
void *worker(void *p) { owns (p as (struct cell *))->value; }
void sink(struct cell *p) { consumes p->value; }
int32 run(struct cell *p, int32 n) { consumes p->value; requires 0 <= n; ensures result == 0 or result == 1;
} by {
    step(); step(); step(); step(); step(); step();
    if rc == 0 {
        step_until(loop(0).entry);
        loop { invariant 0 <= i and i <= n; decreases n - i; }
        step(); close();
    } else { step(); step(); close(); }
}
```

```expect
pass
```
