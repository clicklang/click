# A collecting helper cannot hide a blocking join by delegation

```c filename=forward.c
#include <pthread.h>
#include <stddef.h>

int collect(pthread_t t) { return pthread_join(t, NULL); }
int forward(pthread_t t) { return collect(t); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "forward.c";

int32 collect(pthread_t t) {
    consumes child: completion(t);
    ensures result == 0;
} by {
    step(pthread_join, { child: child });
    step();
    close();
}

int32 forward(pthread_t t) diverges {
    consumes child: completion(t);
    ensures result == 0;
} by {
    step(collect, { child: child });
}
```

```expect
fail: a terminating collector cannot join a worker declared `diverges`
```
