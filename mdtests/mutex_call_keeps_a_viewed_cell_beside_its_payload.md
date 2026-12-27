# A call that may lock keeps a viewed cell beside its payload

No thread can write a cell while someone views it, so the mutex cannot protect
`*seen`, and `bump` leaves it alone.

```c filename=view.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void bump(struct counter *c) {
    pthread_mutex_lock(&c->mu);
    c->value = 7u;
    pthread_mutex_unlock(&c->mu);
}
void use_bump(struct counter *c, int *seen) {
    bump(c);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "view.c";
resource counter_state(c: struct counter*) {
    field value: uint32;
    owns c->value;
    fact c->value == value;
}
void bump(struct counter* c) {
    owns access: mutex_use(&c->mu, counter_state(c));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    step();
    let next = fold(counter_state(c), { value: c->value });
    step(pthread_mutex_unlock, { access: access, guard: g, state: next });
    step();
    close();
}
void use_bump(struct counter* c, int32* seen) {
    owns access: mutex_use(&c->mu, counter_state(c));
    views *seen;
    requires separate(memory(*seen), memory(c->mu));
    ensures *seen == old(*seen);
} by {
    step(bump, { access: access });
    step();
    close();
}
```

```expect
pass
```
