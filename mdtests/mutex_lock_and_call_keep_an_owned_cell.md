# A lock and a call keep a cell the thread owns

The control for
[mutex_first_lock_forgets_the_entry_value_rejected.md](mutex_first_lock_forgets_the_entry_value_rejected.md) and
[mutex_call_forgets_the_entry_value_rejected.md](mutex_call_forgets_the_entry_value_rejected.md):
each forgets protected memory, and the thread owns `*q`, so it is not
protected.

```c filename=mutex_lock_and_call_keep_an_owned_cell.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void set7(struct counter *c) {
    pthread_mutex_lock(&c->mu);
    c->value = 7u;
    pthread_mutex_unlock(&c->mu);
}
void twice(struct counter *c, int *q) {
    set7(c);
    set7(c);
}
unsigned int peek(struct counter *c, int *q) {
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
verifying "mutex_lock_and_call_keep_an_owned_cell.c";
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
void twice(struct counter* c, int32* q) {
    owns access: mutex_use(&c->mu, cs(c));
    owns *q;
    requires separate(memory(*q), memory(c->mu));
    ensures *q == old(*q);
} by {
    step(set7, { access: access });
    step(set7, { access: access });
    step();
    close();
}
uint32 peek(struct counter* c, int32* q) {
    owns access: mutex_use(&c->mu, cs(c));
    owns *q;
    requires separate(memory(*q), memory(c->mu));
    ensures *q == old(*q);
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
pass
```
