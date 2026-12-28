# Consuming and producing a guard requires replacing the acquisition

```c filename=mutex_guard_replacement_requires_relock.c
#include <pthread.h>
void pretend(pthread_mutex_t *mu) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_replacement_requires_relock.c";

void pretend(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    consumes before: mutex_guard(mu);
    produces after: mutex_guard(mu);
}
```

```expect
fail: a function cannot return with a held mutex
```
