# Forwarding a launch cannot hide the worker's required memory

The caller can write the handle. It cannot provide the worker's cell.

```c filename=completion_missing_input.c
#include <pthread.h>
struct cell { int value; };
void *worker(void *p) {
    struct cell *q = p;
    q->value = 1;
    return 0;
}
int launch(void *job, pthread_t *out) {
    return pthread_create(out, 0, worker, job);
}
void run(struct cell *p) {
    pthread_t h;
    if (launch(p, &h) == 0) pthread_join(h, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_missing_input.c";

void *worker(void *p) { owns (p as (struct cell *))->value; }

int launch(void *job, pthread_t *out) {
    if result == 0 {
        produces child: completion(*out, worker(job));
    }
} by {
    step(); step(); close();
}

void run(struct cell *p) {
    ensures 1 == 1;
} by {
    step();
    let { child: pending } = step(launch);
}
```

```expect
fail: a required resource is not available
```
