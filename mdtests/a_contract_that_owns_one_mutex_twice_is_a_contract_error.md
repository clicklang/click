# A contract that owns one mutex twice is a contract error

A contract cannot name one mutex permission in two clauses. The refusal says
that the contract has to change, not that the verifier failed.

```c filename=a_contract_that_owns_one_mutex_twice_is_a_contract_error.c
#include <pthread.h>
int f(pthread_mutex_t *m) { return 1; }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_contract_that_owns_one_mutex_twice_is_a_contract_error.c";

int32 f(pthread_mutex_t* m) {
    owns first: mutex_use(m);
    owns second: mutex_use(m);
    ensures result == 1;
}
```

```expect
fail: duplicate resource fact `owns mutex_use(m)`
```
