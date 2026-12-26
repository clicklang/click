# A worker can take a pointer without taking the pointed-to memory

The worker only echoes its argument. The parent keeps the cell while the
worker runs. Joining the empty transfer must leave the parent's write intact.

```c filename=worker_empty_input.c
#include <pthread.h>
void *identity(void *p) { return p; }
int run(int *p) {
    pthread_t child;
    if (pthread_create(&child, 0, identity, p) != 0) return 0;
    *p = 42;
    pthread_join(child, 0);
    return *p;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "worker_empty_input.c";

void *identity(void *p) { ensures result == p; }
int run(int *p) {
    owns *p;
    ensures result == 0 or result == 42;
} by {
    step();
    let { child: echo } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    step();
    step(pthread_join, { child: echo });
    step();
    close();
}
```

```expect
pass
```
