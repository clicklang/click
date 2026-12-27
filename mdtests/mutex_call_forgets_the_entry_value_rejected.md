# A call that may lock forgets the protected value at entry

`twice` lends its permission to `set7`, which writes the value. The caller of
`set7` never owns the value, but it may not go on believing its contract's.

```c filename=mutex_call_forgets_the_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void set7(struct counter *c) {
    pthread_mutex_lock(&c->mu);
    c->value = 7u;
    pthread_mutex_unlock(&c->mu);
}
void twice(struct counter *c) {
    set7(c);
    set7(c);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_call_forgets_the_entry_value_rejected.c";
resource cs(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
void set7(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let next = fold(cs(c), { value: c->value });
    step(pthread_mutex_unlock, { access: access, guard: g, state: next });
    step();
    close();
}
void twice(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
    ensures c->value == old(c->value);
} by {
    step(set7, { access: access });
    step(set7, { access: access });
    step();
    close();
}
```

```expect
fail: c->value == old(c->value)
```
