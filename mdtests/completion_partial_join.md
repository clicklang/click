# A collector must join on every returning path

```c filename=completion_partial_join.c
#include <pthread.h>
int wait_if(pthread_t h, int enabled) {
    if (enabled) return pthread_join(h, 0);
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_partial_join.c";

int wait_if(pthread_t h, int enabled) {
    consumes item: completion(h);
    ensures result == 0;
} by {
    branch {
        true => { step(pthread_join, { child: item }); step(); close(); }
        false => {}
    }
    step();
}
```

```expect
fail: a collecting helper must join every consumed completion
```
