# A local declared before the create outcome is known keeps its owner

`saved` is declared after `pthread_create` and before the branch that decides
whether it succeeded. Either outcome owns its storage, so both arms may write it.

```c filename=modeled_pthread_local_declared_before_the_outcome_is_owned.c
#include <pthread.h>
#include <stddef.h>

struct cell { int value; };

void *worker(void *p) {
    struct cell *q = p;
    q->value = 77;
    return NULL;
}

int run(struct cell *p) {
    pthread_t h;
    int rc = pthread_create(&h, NULL, worker, p);
    int saved = rc;
    int unrelated = 7;
    if (saved != 0) {
        saved = 7;
        return saved;
    }
    pthread_join(h, NULL);
    saved = unrelated;
    return saved;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "modeled_pthread_local_declared_before_the_outcome_is_owned.c";

void *worker(void *p) {
    owns (p as (struct cell *))->value;
}

int32 run(struct cell *p) {
    owns p->value;
    ensures result == 7;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    branch {
        true => {
            step();
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
