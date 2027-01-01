# A contract that owns one mutex without and with its contents is a contract error

The clauses are written in the other order than in
`a_contract_that_owns_one_mutex_with_and_without_contents_is_a_contract_error`.

```c filename=a_contract_that_owns_one_mutex_without_and_with_contents_is_a_contract_error.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; int limit; };
int f(struct counter *c) { return 1; }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_contract_that_owns_one_mutex_without_and_with_contents_is_a_contract_error.c";

resource contents(c: struct counter*) {
    owns c->value;
}

int32 f(struct counter* c) {
    owns first: mutex_use(&c->mu);
    owns second: mutex_use(&c->mu, contents(c));
    ensures result == 1;
}
```

```expect
fail: duplicate resource fact `owns mutex_use(&c->mu
```
