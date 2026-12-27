# A completion has no duplicable view

A caller can lend a completion to a preserving contract using `owns`. It cannot use `views` to multiply the authority to collect.

```c filename=completion_no_view.c
#include <pthread.h>
void inspect(pthread_t h) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_no_view.c";

void inspect(pthread_t h) {
    views completion(h);
}
```

```expect
fail: completion authority is owned and cannot be viewed or duplicated
```
