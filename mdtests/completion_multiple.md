# Preserve and consume individual rights to the same worker

The outer collector returns void and still releases the second worker’s result. The other right keeps its original name across both calls.

```c filename=completion_multiple.c
#include <pthread.h>
void *echo(void *p) { return p; }
pthread_t second(pthread_t a, pthread_t b) { return b; }
int wait_one(pthread_t h, pthread_t other) { return pthread_join(h, 0); }
void wait_last(pthread_t a, pthread_t b) { wait_one(second(a, b), a); }
int run(void *p, void *q) {
    pthread_t a;
    pthread_t b;
    if (pthread_create(&a, 0, echo, p) != 0) return 1;
    if (pthread_create(&b, 0, echo, q) != 0) return pthread_join(a, 0);
    wait_last(a, b);
    return pthread_join(a, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_multiple.c";

void *echo(void *p) { ensures result == p; }

pthread_t second(pthread_t a, pthread_t b) {
    owns first: completion(a);
    owns last: completion(b);
    ensures result == b;
}
int wait_one(pthread_t h, pthread_t other) {
    consumes item: completion(h);
    owns kept: completion(other);
    ensures result == 0;
} by {
    step(pthread_join, { child: item });
    step();
    close();
}

void wait_last(pthread_t a, pthread_t b) {
    owns earlier: completion(a);
    consumes later: completion(b);
} by {
    step(second, { first: earlier, last: later });
    step(wait_one, { item: later, kept: earlier });
    step();
    close();
}

int run(void *p, void *q) {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    let { child: one } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    let { child: two } = step(pthread_create);
    branch {
        true => { step(pthread_join, { child: one }); step(); close(); }
        false => {}
    }
    step(wait_last, { earlier: one, later: two });
    have call(wait_last, 0).completion.result == q by close();
    step(pthread_join, { child: one });
    have call(pthread_join, 1).completion.result == p by close();
    step();
    close();
}
```

```expect
pass
```
