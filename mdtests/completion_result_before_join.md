# Launching an invocation does not make its return available

```c filename=completion_result_before_join.c
#include <pthread.h>
void *echo(void *p) { return p; }
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    return pthread_join(h, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_result_before_join.c";

void *echo(void *p) { ensures result == p; }
int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    let { child: pending } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    have call(pthread_create, 0).completion.result == p by close();
    step(pthread_join, { child: pending });
    step();
    close();
}
```

```expect
fail: has no collected return value
```
