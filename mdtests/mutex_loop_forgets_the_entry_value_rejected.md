# A loop that may lock forgets the protected value at entry

Each pass lends the loop's `mutex_use` to `set7`, which writes the value. The
loop owns no protected memory, but the permission lets it change that memory.

```c filename=mutex_loop_forgets_the_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; unsigned int value; };
void set7(struct counter *c) {
    pthread_mutex_lock(&c->mu);
    c->value = 7u;
    pthread_mutex_unlock(&c->mu);
}
void many(struct counter *c, int n) {
    int i;
    i = 0;
    while (i < n) {
        set7(c);
        i = i + 1;
    }
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_loop_forgets_the_entry_value_rejected.c";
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
void many(struct counter* c, int32 n) {
    owns access: mutex_use(&c->mu, cs(c));
    requires 0 <= n;
    ensures c->value == old(c->value);
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        maintain by {
            step(set7, { access: access });
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: c->value == old(c->value)
```
