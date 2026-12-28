# A wrapper may save the actual launch status but cannot replace it

```c filename=completion_launch_status.c
#include <pthread.h>
void *echo(void *p) { return p; }
int launch(pthread_t *out, void *p) {
    int rc = pthread_create(out, 0, echo, p);
    return rc == 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_launch_status.c";

void *echo(void *p) { ensures result == p; }

int launch(pthread_t *out, void *p) {
    if result == 0 {
        produces started: completion(*out, echo(p));
    }
} by {
    step();
    step();
    step();
    step();
}
```

```expect
fail: a launch must return the status of the declared invocation
```
