# A call that may lock the mutex forgets protected memory

`outer` holds only a use of the mutex. The helper it calls stores 7 under the
lock, so the value `outer` was called with is gone when the helper returns.

```c filename=mutex_use_call_forgets_a_required_protected_value.c
#include <pthread.h>
#include <stddef.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void set7(struct counter *counter) {
    pthread_mutex_lock(&counter->mu);
    counter->value = 7u;
    pthread_mutex_unlock(&counter->mu);
}
void outer(struct counter *counter) {
    set7(counter);
}
unsigned int run(struct counter *counter) {
    counter->value = 100u;
    pthread_mutex_init(&counter->mu, NULL);
    outer(counter);
    pthread_mutex_destroy(&counter->mu);
    return counter->value;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_use_call_forgets_a_required_protected_value.c";
resource counter_state(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
void set7(struct counter* counter) {
    owns access: mutex_use(&counter->mu, counter_state(counter));
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    let restored = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void outer(struct counter* counter) {
    owns access: mutex_use(&counter->mu, counter_state(counter));
    requires counter->value == 100;
    ensures counter->value == 100;
} by {
    step(set7, { access: access });
    step();
    close();
}
uint32 run(struct counter* counter) {
    owns counter->mu;
    requires aligned(&counter->mu, 8);
    owns counter->value;
    ensures result == 100;
} by {
    step();
    let initial = fold(counter_state(counter), { value: counter->value });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: initial });
    step(outer, { access: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(initial);
    step();
    close();
}
```

```expect
fail: ensures counter->value == 100
```
