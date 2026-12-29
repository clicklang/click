# A function that can lock may not require a value the lock protects

The requirement is written through a predicate, which reads the same memory.

```c filename=mutex_contract_requires_an_entry_value_rejected.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
void leave(struct counter *c) {
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_contract_requires_an_entry_value_rejected.c";
resource counter_state(c: struct counter*) {
    field value: int32;
    owns c->value;
    fact c->value == value;
}
predicate is_five(c: struct counter*) { c->value == 5 }
void leave(struct counter *c) {
    owns access: mutex_use(&c->mu, counter_state(c));
    requires is_five(c);
    ensures 0 == 0;
} by {
    step();
    close();
}
```

```expect
fail: the contract of `leave` uses the value `c->value` had at entry, but `leave` neither owns nor views that memory then
```
