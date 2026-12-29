# A forwarding body must establish the worker signature on its own

Even without a client, a helper that passes an integer-returning worker
does not implement the declared launch operation.

```c filename=completion_wrong_abi.c
#include <pthread.h>
int wrong(void *arg) { return 0; }
int launch(pthread_t *out, void *job) {
    return pthread_create(out, 0, wrong, job);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_wrong_abi.c";

int wrong(void *arg) { ensures result == 0; }

int launch(pthread_t *out, void *job) {
    if result == 0 {
        produces pending: completion(*out, wrong(job));
    }
} by {
    step();
    step();
    close();
}
```

```expect
fail: callback signature mismatch: expected void* (void*), got int (void*)
```
