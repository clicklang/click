# A loop that releases a mutex keeps no protected value

Another thread may write `c->value` after each `give`, so the value read is not
the one the memory holds at the next pass.

```c filename=mutex_loop_keeps_no_value_across_passes_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
void take(struct counter *c) {
    pthread_mutex_lock(&c->mu);
}
void give(struct counter *c) {
    pthread_mutex_unlock(&c->mu);
}
int run(struct counter *c, int n) {
    int i;
    int last;
    i = 0;
    last = 0;
    while (i < n) {
        take(c);
        last = c->value;
        give(c);
        i = i + 1;
    }
    return last;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_loop_keeps_no_value_across_passes_rejected.c";
resource counter_state(c: struct counter*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}
void take(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    produces mutex_guard(&c->mu);
    produces c->value;
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    close();
}
void give(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    consumes mutex_guard(&c->mu);
    consumes state: counter_state(c);
} by {
    step();
    step();
    close();
}
int32 run(struct counter *c, int32 n) {
    owns access: mutex_use(&c->mu, counter_state(c));
    requires 1 <= n;
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant i == 0 or last == c->value;
        maintain by {
            step(take, { access: access });
            step();
            let state = fold(counter_state(c), { value: c->value });
            step(give, { access: access, state: state });
            step();
            close();
        }
    }
    step();
    close();
}
```

```expect
fail: `i == 0 or last == c->value` remained open
```
