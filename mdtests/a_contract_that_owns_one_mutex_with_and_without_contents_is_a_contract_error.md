# A contract that owns one mutex with and without its contents is a contract error

The second clause omits the contents the first one names, and both are a
permission to use the same mutex.

```c filename=a_contract_that_owns_one_mutex_with_and_without_contents_is_a_contract_error.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
int f(struct counter *c) { return 1; }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_contract_that_owns_one_mutex_with_and_without_contents_is_a_contract_error.c";

resource contents(c: struct counter*) {
    owns c->value;
}

int32 f(struct counter* c) {
    owns first: mutex_use(&c->mu, contents(c));
    owns second: mutex_use(&c->mu);
    ensures result == 1;
}
```

```expect
fail: duplicate resource fact `owns mutex_use(&c->mu)`
```
