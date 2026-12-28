# A function that can lock may state values it holds

`c->value` is owned at entry in the first function, viewed in the second, and
inside the resource the third gives back. Nothing can write it before then.

The last contract reads no protected memory: it names an address, and a value
at exit.

```c filename=mutex_contract_states_a_value_it_holds.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
void own(struct counter *c) {
}
void look(struct counter *c) {
}
void release(struct counter *c) {
    pthread_mutex_unlock(&c->mu);
}
void address(struct counter *c) {
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_contract_states_a_value_it_holds.c";
resource counter_state(c: struct counter*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}
void own(struct counter *c) {
    owns mutex_use(&c->mu);
    owns c->value;
    requires c->value == 5;
    ensures c->value == old(c->value);
} by { step(); step(); close(); }
void look(struct counter *c) {
    owns mutex_use(&c->mu);
    views c->value;
    ensures c->value == old(c->value);
} by { step(); step(); close(); }
void release(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    consumes guard: mutex_guard(&c->mu);
    consumes state: counter_state(c);
    requires 0 <= c->value;
} by {
    step(pthread_mutex_unlock, { access: access, guard: guard, state: state });
    step();
    close();
}
void address(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    requires separate(memory(c->value), memory(c->mu));
    ensures c->value == c->value;
} by { step(); step(); close(); }
```

```expect
pass
```
