# A contract that owns one mutex with two contents is a contract error

One mutex protects one resource, and a contract names its permission once.

```c filename=a_contract_that_owns_one_mutex_with_two_contents_is_a_contract_error.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; int limit; };
int f(struct counter *c) { return 1; }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_contract_that_owns_one_mutex_with_two_contents_is_a_contract_error.c";

resource value(c: struct counter*) {
    owns c->value;
}

resource limit(c: struct counter*) {
    owns c->limit;
}

int32 f(struct counter* c) {
    owns first: mutex_use(&c->mu, value(c));
    owns second: mutex_use(&c->mu, limit(c));
    ensures result == 1;
}
```

```expect
fail: duplicate resource fact `owns mutex_use(&c->mu
```
