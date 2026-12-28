# Repacking a guard cannot replace an acquisition

Consuming one wrapper and producing another on the same use requires
a new lock acquisition. The new tag and the fresh wrapper still carry
the input guard.

```c filename=mutex_guard_package_requires_relock.c
#include <pthread.h>
void pretend(pthread_mutex_t *mu) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_package_requires_relock.c";

resource holding(m: void*) {
    field tag: int32;
    owns mutex_guard(m);
}

void pretend(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    consumes before: holding(mu);
    produces after: holding(mu);
} by {
    unfold(before);
    let after = fold(holding(mu), { tag: 1 });
    step();
    step();
    close();
}
```

```expect
fail: a function cannot return with a held mutex
```
