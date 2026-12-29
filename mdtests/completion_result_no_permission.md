# Returning a non-null address grants no read permission

The worker takes no memory. The parent can use its postcondition about the
returned address, but the final C read still needs permission for the cell.

```c filename=completion_result_no_permission.c
#include <pthread.h>
void *echo(void *p) { return p; }
int run(int *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 0;
    pthread_join(h, 0);
    return *p;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_result_no_permission.c";

void *echo(void *p) {
    requires p != 0;
    ensures result != 0;
}
int run(int *p) {
    requires p != 0;
    ensures true;
} by {
    step();
    let { child: pending } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    step(pthread_join, { child: pending });
    have call(pthread_join, 0).completion.result != 0 by close();
    step();
}
```

```expect
fail: missing resource fact `views p[0]`
```
