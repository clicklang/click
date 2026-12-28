# A failed launch leaves the first named child outstanding

The failure path still needs to collect the successful first invocation.

```c filename=completion_uncollected.c
#include <pthread.h>
#include <stddef.h>

struct cell { int value; };

void *worker(void *p) {
    struct cell *q = p;
    q->value = 77;
    return NULL;
}

int run(struct cell *first_task, struct cell *second_task) {
    pthread_t first;
    pthread_t second;
    if (pthread_create(&first, NULL, worker, first_task) != 0) {
        return 0;
    }
    if (pthread_create(&second, NULL, worker, second_task) != 0) {
        return 0;
    }
    (void)pthread_join(first, NULL);
    (void)pthread_join(second, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_uncollected.c";

void *worker(void *p) {
    owns (p as (struct cell *))->value;
}

int32 run(struct cell *first_task, struct cell *second_task) {
    owns first_task->value;
    owns second_task->value;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    let { child: one } = step(pthread_create);
    branch {
        true => { step(); close(); }
        false => {}
    }
    let { child: two } = step(pthread_create);
    branch {
        true => { step(); }
        false => {}
    }
}
```

```expect
fail: a function cannot return with a live pthread completion right
```
