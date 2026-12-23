# A loop that may lock the mutex keeps what the mutex does not protect

Only the footprint of the protected state is forgotten. `counter->other` is
outside it, so its value survives the loop and the call.

```c filename=mutex_use_loop_keeps_an_unprotected_value.c
#include <pthread.h>
#include <stddef.h>
struct counter { pthread_mutex_t mu; unsigned int value; unsigned int other; };
void set7(struct counter *counter) {
    pthread_mutex_lock(&counter->mu);
    counter->value = 7u;
    pthread_mutex_unlock(&counter->mu);
}
void outer(struct counter *counter, int n) {
    int i;
    for (i = 0; i < n; i = i + 1) {
        set7(counter);
    }
}
unsigned int run(struct counter *counter) {
    counter->value = 1u;
    counter->other = 100u;
    pthread_mutex_init(&counter->mu, NULL);
    outer(counter, 1);
    pthread_mutex_destroy(&counter->mu);
    return counter->other;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_use_loop_keeps_an_unprotected_value.c";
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
void outer(struct counter* counter, int32 n) {
    requires 0 <= n;
    owns access: mutex_use(&counter->mu, counter_state(counter));
    owns counter->other;
    requires counter->other == 100;
    ensures counter->other == 100;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant counter->other == 100;
        maintain by {
            step(set7, { access: access });
            step();
            close();
        }
    }
    step();
    close();
}
uint32 run(struct counter* counter) {
    owns counter->mu;
    requires aligned(&counter->mu, 8);
    owns counter->value;
    owns counter->other;
    ensures result == 100;
} by {
    step();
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
pass
```
