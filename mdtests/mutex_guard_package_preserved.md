# A fieldless guard input can be preserved without a use permission

The only entry resource is the wrapper. Opening it establishes `held`
and refolding it preserves the original acquisition.

```c filename=mutex_guard_package_preserved.c
#include <pthread.h>
void pretend(pthread_mutex_t *mu) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_package_preserved.c";

resource holding(m: void*) {
    owns mutex_guard(m);
}

void pretend(pthread_mutex_t *mu) {
    owns holding(mu);
} by {
    unfold(holding(mu));
    have held(mu);
    fold(holding(mu));
    step();
    step();
    close();
}
```

```expect
pass
```
