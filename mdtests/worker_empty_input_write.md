# An empty input contract gives the worker no write permission

Passing the pointer alone does not authorize the worker to modify its cell.

```c filename=worker_empty_input_write.c
#include <pthread.h>
void *overwrite(void *p) {
    *(int *)p = 0;
    return p;
}
int run(int *p) {
    pthread_t child;
    if (pthread_create(&child, 0, overwrite, p) != 0) return 0;
    return pthread_join(child, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "worker_empty_input_write.c";

void *overwrite(void *p) {
    ensures result == p;
} by {
    step();
}
int run(int *p) { owns *p; }
```

```expect
fail: missing resource fact `owns ((char *)p)[0..4]`
```
