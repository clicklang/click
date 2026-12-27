# A collecting helper must actually join the child

A zero status alone supplies no evidence that the child completed.

```c filename=forged_join.c
#include <pthread.h>
int collect(pthread_t h) { return 0; }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "forged_join.c";

int collect(pthread_t h) {
    consumes call: completion(h);
    ensures result == 0;
}
```

```expect
fail: a completion helper must directly return the declared invocation and status
```
