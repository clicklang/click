# Helpers can hand off a guard and its protected field as one resource

The caller receives a single `holding` instance. Opening it exposes the
guard and the field, including the fact that relates the field to its model
value. After the increment, the caller gives both back in one new instance.

```c filename=mutex_guard_package.c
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
verifying "mutex_guard_package.c";

resource holding(obj: struct counter*) {
    field value: uint32;
    owns mutex_guard(&obj->mu);
    owns obj->value;
    fact obj->value == value;
}

resource contents(c: struct counter*) {
    field value: uint32;
    owns c->value;
    fact c->value == value;
}

void take(struct counter *c) {
    owns access: mutex_use(&c->mu, contents(c));
    produces packed: holding(c);
} by {
    let { guard: lock, state: data } = step(pthread_mutex_lock, { access: access });
    unfold(data);
    let packed = fold(holding(c), { value: c->value });
    step();
    close();
}

void give(struct counter *c) {
    consumes h: holding(c);
    owns access: mutex_use(&c->mu, contents(c));
} by {
    let { value: old_value } = unfold(h);
    have c->value == old_value;
    have held(&c->mu);
    let data = fold(contents(c), { value: c->value });
    step();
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
    let { packed: h } = step(take, { access: life });
    let { value: old_value } = unfold(h);
    have c->value == old_value;
    have held(&c->mu);
    step();
    let restored = fold(holding(c), { value: c->value });
    step(give, { access: life, h: restored });
    let { state: final_state } = step(pthread_mutex_destroy, { lifetime: life });
    step();
    close();
}
```

```expect
pass
```
