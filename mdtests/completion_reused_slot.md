# Overwriting a handle slot cannot retarget an earlier completion

The caller saves the first handle and reuses the output slot. When the
second creation fails the saved copy still identifies the first worker.

```c filename=completion_reused_slot.c
#include <pthread.h>
#include <stddef.h>
struct cell { int value; };
void *worker(void *p) {
    struct cell *q = p;
    q->value = 17;
    return NULL;
}
int run(struct cell *a, struct cell *b) {
    pthread_t h;
    if (pthread_create(&h, NULL, worker, a) != 0) return 0;
    pthread_t saved = h;
    if (pthread_create(&h, NULL, worker, b) != 0) {
        pthread_join(saved, NULL);
        return 0;
    }
    pthread_join(h, NULL);
    pthread_join(saved, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_reused_slot.c";

void *worker(void *p) {
    owns (p as (struct cell *))->value;
    ensures (p as (struct cell *))->value == 17;
}

int run(struct cell *a, struct cell *b) {
    owns a->value;
    owns b->value;
    ensures result == 1 implies a->value == 17 and b->value == 17;
} by {
    step();
    let { child: one } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    step();
    step();
    let { child: two } = step(pthread_create);
    branch {
        true => {
            step(pthread_join, { child: one });
            step();
            close();
        }
        false => {}
    }
    step(pthread_join, { child: two });
    step(pthread_join, { child: one });
    step();
    close();
}
```

```expect
pass
```
