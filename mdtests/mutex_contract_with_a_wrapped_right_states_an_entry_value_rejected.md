# A resource that holds a mutex use counts as the use

`holder` owns the `mutex_use`, so its owner can unfold it and lock.

```c filename=mutex_contract_with_a_wrapped_right_states_an_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
void leave(struct counter *c) {
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_contract_with_a_wrapped_right_states_an_entry_value_rejected.c";
resource counter_state(c: struct counter*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}
resource holder(c: struct counter*) { owns mutex_use(&c->mu, counter_state(c)); }
void leave(struct counter *c) {
    owns holder(c);
    ensures c->value == old(c->value);
} by {
    step();
    close();
}
```

```expect
fail: the contract of `leave` uses the value `c->value` had at entry, but `leave` neither owns nor views that memory then
```
