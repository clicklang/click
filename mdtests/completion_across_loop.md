# An unchanged completion can cross a loop

The child keeps the loan throughout the loop. Only the selected join
returns the cell to the caller.

```c filename=completion_across_loop.c
#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *p) { struct cell *q = p; q->value = 77; return NULL; }
void sink(struct cell *p) { }
int run(struct cell *p) {
    pthread_t h; int i = 0; int rc;
    rc = pthread_create(&h, NULL, worker, p);
    if (rc != 0) return 0;
    while (i < 2) { i++; }
    pthread_join(h, NULL); sink(p);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_across_loop.c";
void *worker(void *p) { owns (p as (struct cell *))->value; }
void sink(struct cell *p) { consumes p->value; }
int32 run(struct cell *p) { consumes p->value; ensures result == 0 or result == 1;
} by {
    step(); step(); step(); step();
    let { child: job } = step(pthread_create);
    step();
    if rc == 0 {
        step_until(loop(0).entry);
        loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
        step(pthread_join, { child: job });
        step(); step(); close();
    } else { step(); step(); close(); }
}
```

```expect
pass
```
