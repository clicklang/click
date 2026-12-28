# A guard and a field do not prove a wrapper's value fact

The helper really acquires the mutex and owns the field. The protected
state permits any counter value, so the helper cannot promise a wrapper
that says the value is 42.

```c filename=mutex_guard_package_output_fact.c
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
verifying "mutex_guard_package_output_fact.c";

resource holding(c: struct counter*) {
    owns mutex_guard(&c->mu);
    owns c->value;
    fact c->value == 42;
}

resource contents(c: struct counter*) {
    field value: uint32;
    owns c->value;
    fact c->value == value;
}

void take(struct counter *c) {
    owns access: mutex_use(&c->mu, contents(c));
    produces holding(c);
} by {
    let { guard: lock, state: data } = step(pthread_mutex_lock, { access: access });
    unfold(data);
    step();
    close();
}
```

```expect
fail: missing resource fact `owns holding(c)`
```
