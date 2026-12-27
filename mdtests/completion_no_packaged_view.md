# A view cannot duplicate a wrapped completion

The view would have to reach the completion inside `ticket`. The outer
wrapper is declared first so validation must follow the definitions.

```c filename=wrapped.c
#include <pthread.h>
void keep(pthread_t h) {}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "wrapped.c";

resource job(h: uint64) {
    owns ticket(h);
}

resource ticket(h: uint64) {
    owns completion(h);
}

void keep(pthread_t h) {
    views job(h);
}
```

```expect
fail: completion authority is owned and cannot be viewed or duplicated
```
