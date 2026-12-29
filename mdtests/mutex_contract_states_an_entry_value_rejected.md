# A function that can lock may not state a value the lock protects

Another thread may write `c->value` until this function acquires the mutex, so
the value at entry says nothing of the value acquired. A caller that believed the
claim could take the two for the same.

The protected resource has a field for the value. A function that needs it can
own the resource, or view the memory, at entry.

```c filename=mutex_contract_states_an_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
void leave(struct counter *c) {
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_contract_states_an_entry_value_rejected.c";
resource counter_state(c: struct counter*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}
void leave(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    ensures c->value == old(c->value);
} by {
    step();
    close();
}
```

```expect
fail: the contract of `leave` uses the value `c->value` had at entry, but `leave` neither owns nor views that memory then
```
