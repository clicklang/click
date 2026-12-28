# An empty worker contract cannot read through the argument

The parent can pass the pointer itself. Loading the pointed-to pointer
also needs a readable cell in the worker's contract.

```c filename=worker_empty_input_read.c
#include <pthread.h>
void *load(void *p) { return *(void **)p; }
int run(void **p) {
    pthread_t child;
    if (pthread_create(&child, 0, load, p) != 0) return 0;
    return pthread_join(child, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "worker_empty_input_read.c";

void *load(void *p) {
    requires p != 0;
    ensures result == old((p as (void **))[0]);
} by {
    step();
}
int run(void **p) { owns *p; }
```

```expect
fail: missing resource fact `views p[0]`
```
