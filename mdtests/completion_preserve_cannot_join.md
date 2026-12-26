# A preserving contract cannot collect the worker

The caller keeps this completion in its frame. Naming it in a preserving
helper does not give the helper a right to consume.

```c filename=completion_preserve_cannot_join.c
#include <pthread.h>
int observe(pthread_t h) { return pthread_join(h, 0); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_preserve_cannot_join.c";

int observe(pthread_t h) {
    owns right: completion(h);
} by {
    step(pthread_join, { child: right });
}
```

```expect
fail: handle does not name a live child
```
