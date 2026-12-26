# A collecting call names the worker's return separately from its status

Both threads run the same function. The helper collects the second one.
Its result keeps naming that worker's value after the direct join of the
first. Neither call writes a C result slot.

```c filename=completion_result.c
#include <pthread.h>
void *echo(void *p) { return p; }
int wait_for(pthread_t h) { return pthread_join(h, 0); }
int run(void *p, void *q) {
    pthread_t a;
    pthread_t b;
    if (pthread_create(&a, 0, echo, p) != 0) return 1;
    if (pthread_create(&b, 0, echo, q) != 0) return pthread_join(a, 0);
    wait_for(b);
    return pthread_join(a, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_result.c";

void *echo(void *p) { ensures result == p; }

int wait_for(pthread_t h) {
    consumes task: completion(h);
    ensures result == 0;
} by {
    step(pthread_join, { child: task });
    step();
    close();
}

int run(void *p, void *q) {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    let { child: first } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    let { child: second } = step(pthread_create);
    branch {
        true => {
            step(pthread_join, { child: first });
            have call(pthread_join, 0).completion.result == p by close();
            step();
            close();
        }
        false => {}
    }
    step(wait_for, { task: second });
    have call(wait_for, 0).result == 0 by close();
    step(pthread_join, { child: first });
    have call(pthread_join, 1).completion.result == p by close();
    have call(wait_for, 0).completion.result == q by close();
    step();
    close();
}
```

```expect
pass
```
