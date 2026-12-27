# A completion can be indexed by a handle read from memory

The helper borrows the slot for reading and consumes the separate completion. Its caller gets the worker’s result and keeps the slot.

```c filename=completion_slot_input.c
#include <pthread.h>
void *echo(void *p) { return p; }
int collect(pthread_t *slot) {
    return pthread_join(*slot, 0);
}
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    return collect(&h);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_slot_input.c";

void *echo(void *p) { ensures result == p; }

int collect(pthread_t *slot) {
    views *slot;
    consumes child: completion(*slot);
    ensures result == 0;
} by {
    step(pthread_join, { child: child });
    step();
    close();
}

int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    let { child: job } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    step(collect, { child: job });
    have call(collect, 0).completion.result == p by close();
    step();
    close();
}
```

```expect
pass
```
