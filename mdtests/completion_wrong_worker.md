# A launch must suspend the worker it declares

The two callbacks have the same C signature and result. A helper cannot
advertise the guarantee of one while launching the other.

```c filename=wrong_worker.c
#include <pthread.h>
void *first(void *p) { return p; }
void *second(void *p) { return p; }
int launch(pthread_t *out, void *job) {
    return pthread_create(out, 0, second, job);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "wrong_worker.c";

void *first(void *p) { ensures result == p; }
void *second(void *p) { ensures result == p; }

int launch(pthread_t *out, void *job) {
    if result == 0 {
        produces child: completion(*out, first(job));
    }
}
```

```expect
fail: a launch must suspend the declared worker, argument and handle slot exactly once
```
