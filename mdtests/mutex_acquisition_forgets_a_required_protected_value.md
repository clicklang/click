# A required protected value is stale once the lock is taken

The contract reads `counter->value`, which the mutex protects and this function
does not own. Another thread may change it before the lock is acquired, so the
requirement says nothing about the acquired state.

```c filename=mutex_acquisition_forgets_a_required_protected_value.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
unsigned int first(struct counter *counter) {
    unsigned int v;
    pthread_mutex_lock(&counter->mu);
    v = counter->value;
    pthread_mutex_unlock(&counter->mu);
    return v;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
resource counter_state(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
verifying "mutex_acquisition_forgets_a_required_protected_value.c";
uint32 first(struct counter *counter) {
    owns access: mutex_use(&counter->mu, counter_state(counter));
    requires counter->value == 3;
    ensures result == 3;
} by {
    step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let r = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, { access: access, guard: g, state: r });
    step();
}
```

```expect
fail: ensures result == 3
```
