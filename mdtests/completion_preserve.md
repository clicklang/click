# Preserving a named completion through a copied handle grants one join

The helper copies the handle while the parent retains the same right.
Joining through the copy consumes that right exactly once.

```c filename=completion_preserve.c
#include <pthread.h>
#include <stddef.h>

struct cell { int value; };
void *worker(void *p) {
    struct cell *q = p;
    q->value = 77;
    return NULL;
}
pthread_t forward(pthread_t h) { return h; }
int run(struct cell *p) {
    pthread_t h;
    if (pthread_create(&h, NULL, worker, p) != 0) return 0;
    pthread_t saved = forward(h);
    h = 0;
    pthread_join(saved, NULL);
    pthread_join(saved, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_preserve.c";

void *worker(void *p) { owns (p as (struct cell *))->value; }

uint64 forward(uint64 h) {
    owns right: completion(h);
    ensures result == h;
}

int32 run(struct cell *p) {
    owns p->value;
    ensures result == 0 or result == 1;
} by {
    step();
    let { child: writing } = step(pthread_create);
    branch {
        true => { step(); close(); }
        false => {}
    }
    step();
    step(forward, { right: writing });
    step();
    step();
    step(pthread_join, { child: writing });
    step(pthread_join, { child: writing });
}
```

```expect
fail: no live completion right for this handle
```
