# A thread joined before a call throws

The true control for `a_thread_is_unjoined_when_a_call_throws.md`.

```c filename=a_thread_joined_before_a_call_throws.c
#include <pthread.h>
#include <stdlib.h>

void may(void);

void *worker(void *a) {
    int *q = a;
    free(q);
    return NULL;
}

int f(void) {
    int *p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    pthread_t t;
    if (pthread_create(&t, NULL, worker, p) != 0) {
        free(p);
        return 0;
    }
    pthread_join(t, NULL);
    may();
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_thread_joined_before_a_call_throws.c";

extern void may() throws int32 {
    ensures 0 == 0;
}

void* worker(void* a) {
    consumes allocation(a as (int32*), 4);
    consumes (a as (int32*))[0..1];
    ensures result == 0;
}

int32 f() throws int32 {
    ensures 0 == 0;
}
```

```expect
pass
```
