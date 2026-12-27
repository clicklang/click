# A completion has exactly one owner

A count cannot turn one worker into two joinable invocations.

```c filename=completion_no_quantity.c
#include <pthread.h>
void inspect(pthread_t h) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_no_quantity.c";

void inspect(pthread_t h) {
    owns 2 of completion(h);
}
```

```expect
fail: `completion` is exclusive and not countable
```
