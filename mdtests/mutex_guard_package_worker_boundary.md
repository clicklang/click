# A worker cannot return a packaged acquisition to its parent

The synchronous contract for `take` can return the folded guard. Starting
the same function as a worker would leave the joining thread holding an
acquisition made by a different thread.

```c filename=mutex_guard_package_worker_boundary.c
#include <pthread.h>
void *take(void *arg) {
    pthread_mutex_lock(arg);
    return arg;
}
void run(pthread_mutex_t *mu) {
    pthread_t h;
    if (pthread_create(&h, 0, take, mu) != 0) return;
    pthread_join(h, 0);
    pthread_mutex_unlock(mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_package_worker_boundary.c";

resource holding(m: void*) {
    owns mutex_guard(m);
}

void *take(void *arg) {
    owns mutex_use(arg);
    produces holding(arg);
    ensures result == arg;
} by {
    step();
    fold(holding(arg));
    step();
    close();
}
void run(pthread_mutex_t *mu) {
    owns mutex_use(mu);
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    step();
    step();
    close();
}
```

```expect
fail: mutex guards cannot transfer across a worker boundary
```
