# A helper can expose the pieces of protected state

The caller updates the field directly. Only the function bodies need the
folded instance that the runtime gives out and takes back.

```c filename=mutex_guard_open_payload.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned value; };
void take(struct counter *c) { pthread_mutex_lock(&c->mu); }
void give(struct counter *c) { pthread_mutex_unlock(&c->mu); }
void increment(struct counter *c) {
    pthread_mutex_init(&c->mu, 0);
    take(c);
    c->value++;
    give(c);
    pthread_mutex_destroy(&c->mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_open_payload.c";

resource contents(c: struct counter*) {
    field value: uint32;
    owns c->value;
    fact c->value == value;
}

void take(struct counter *c) {
    owns access: mutex_use(&c->mu, contents(c));
    produces guard: mutex_guard(&c->mu);
    produces c->value;
} by {
    let { guard: lock, state: data } = step(pthread_mutex_lock, { access: access });
    unfold(data);
    step();
    close();
}

void give(struct counter *c) {
    consumes c->value;
    consumes guard: mutex_guard(&c->mu);
    owns access: mutex_use(&c->mu, contents(c));
} by {
    let data = fold(contents(c), { value: c->value });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: data });
    step();
    close();
}

void increment(struct counter *c) {
    requires aligned(&c->mu, 8);
    owns c->mu;
    consumes initial: contents(c);
    produces final_state: contents(c);
} by {
    let { lifetime: life } = step(pthread_mutex_init, { state: initial });
    let { guard: lock } = step(take, { access: life });
    step();
    step(give, { access: life, guard: lock });
    let { state: final_state } = step(pthread_mutex_destroy, { lifetime: life });
    step();
    close();
}
```

```expect
pass
```
