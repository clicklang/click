# A preserving contract keeps the original invocation available

The verified identity helper receives the right to the selected handle.
The caller can join through its copy after overwriting the original.

```c filename=completion_preserved_copy.c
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
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_preserved_copy.c";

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
    branch { true => { step(); close(); } false => {} }
    step();
    step(forward, { right: writing });
    step();
    have saved == at(statement(2).entry, h) by close();
    step();
    have saved == at(statement(2).entry, h) by close();
    step(pthread_join, { child: writing });
    step();
    close();
}
```

```expect
pass
```
