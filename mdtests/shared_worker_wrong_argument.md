# The worker has to use the same invariant argument

```c filename=pulse.c
#include <stdatomic.h>
#include <pthread.h>
#include <stddef.h>

void *use(void *p) { return p; }

int run(atomic_int *p, atomic_int *q) {
    pthread_t t;
    if (pthread_create(&t, NULL, use, p) != 0) return 0;
    pthread_join(t, NULL);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

void* use(void* p) {
    shares bit(p) as b;
    ensures result == p;
}

int32 run(atomic_int* p, atomic_int* q) {
    shares bit(q) as b;
} by {
    step();
    step();
}
```

```expect
fail: equality of resource argument 1 was not established
```
