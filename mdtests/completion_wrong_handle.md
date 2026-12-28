# A live completion cannot stand in for a different invocation

Both workers have identical contracts. The first right cannot join the
second handle, even though both children have the same parent.

```c filename=completion_wrong_handle.c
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
        (void)pthread_join(first, NULL);
        return 0;
    }
    (void)pthread_join(second, NULL);
    (void)pthread_join(first, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_wrong_handle.c";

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
        true => {
            step(pthread_join, { child: one });
            step();
            close();
        }
        false => {}
    }
    step(pthread_join, { child: one });
    step(pthread_join, { child: one });
    step();
    close();
}
```

```expect
fail: the selected completion does not belong to this thread handle
```
