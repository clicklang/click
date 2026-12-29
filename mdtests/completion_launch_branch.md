# A launcher can return zero on the proven success branch

```c filename=completion_launch_branch.c
#include <pthread.h>
void *echo(void *p) { return p; }
int launch(pthread_t *out, void *p) {
    int rc = pthread_create(out, 0, echo, p);
    if (rc != 0) return rc;
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_launch_branch.c";

void *echo(void *p) { ensures result == p; }

int launch(pthread_t *out, void *p) {
    if result == 0 {
        produces started: completion(*out, echo(p));
    }
} by {
    step();
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    have rc == 0 by close();
    step();
    close();
}
```

```expect
pass
```
