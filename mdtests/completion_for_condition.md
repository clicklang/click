# Check the declared join argument in a for condition

An unsupported result slot is rejected at the call even when the call
appears only in a loop test.

```c filename=completion_for_condition.c
#include <pthread.h>
int wait_once(pthread_t h, void **out) {
    for (; pthread_join(h, out) != 0; ) return 1;
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_for_condition.c";

int wait_once(pthread_t h, void **out) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: requires a null pointer for argument 2
```
