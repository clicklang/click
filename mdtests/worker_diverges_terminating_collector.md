# A helper promising to return cannot collect a blocking worker

```c filename=spin.c
#include <pthread.h>
#include <stddef.h>

void *spin(void *p) {
    while (1) {}
    return p;
}

int collect(pthread_t t) { return pthread_join(t, NULL); }

int run(void *p) {
    pthread_t t;
    if (pthread_create(&t, NULL, spin, p) != 0) return 0;
    collect(t);
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "spin.c";

void* spin(void* p) diverges {
    ensures result == p;
} by {
    loop diverges {
        initialize by close();
        maintain by close();
    }
}

int32 collect(pthread_t t) {
    consumes child: completion(t);
    ensures result == 0;
} by {
    step(pthread_join, { child: child });
    step();
    close();
}

int32 run(void* p) diverges {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => {}
    }
    step();
    step();
    close();
}
```

```expect
fail: a terminating collector cannot join a worker declared `diverges`
```
