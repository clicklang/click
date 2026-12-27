# A first lock forgets the protected value at entry

`peek` borrows the mutex, so it does not own `c->value` until it locks. Another
thread may write the value between the call and the lock, so what the contract
says of it at entry does not describe what `peek` reads.

```c filename=mutex_first_lock_forgets_the_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
unsigned int peek(struct counter *c) {
    unsigned int a;
    pthread_mutex_lock(&c->mu);
    a = c->value;
    pthread_mutex_unlock(&c->mu);
    return a;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_first_lock_forgets_the_entry_value_rejected.c";
resource cs(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
uint32 peek(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
    ensures result == old(c->value);
} by {
    step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let next = fold(cs(c), { value: c->value });
    step(pthread_mutex_unlock, { access: access, guard: g, state: next });
    step();
    close();
}
```

```expect
fail: result == old(c->value)
```
