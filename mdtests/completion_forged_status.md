# A failed launch cannot be presented as a successful call

Discarding the real status and returning zero would let the caller collect
a worker that might never have started.

```c filename=forged_status.c
#include <pthread.h>
void *worker(void *p) { return p; }
int launch(pthread_t *out, void *job) {
    pthread_create(out, 0, worker, job);
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "forged_status.c";

void *worker(void *p) { ensures result == p; }

int launch(pthread_t *out, void *job) {
    if result == 0 {
        produces child: completion(*out, worker(job));
    }
}
```

```expect
fail: a completion helper must directly return the declared invocation and status
```
