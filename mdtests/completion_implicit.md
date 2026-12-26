# The handle selects a completion when the caller omits the map

An unnamed launch and join can go through an ordinary preserving call.
The copied handle selects the same outstanding invocation throughout.

```c filename=completion_implicit.c
#include <pthread.h>
void *worker(void *p) { return p; }
pthread_t forward(pthread_t h) { return h; }
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, worker, p) != 0) return 7;
    return pthread_join(forward(h), 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_implicit.c";

void *worker(void *p) {
    owns (p as (int32 *))[0..1];
    ensures result == p;
}
pthread_t forward(pthread_t h) {
    owns right: completion(h);
    ensures result == h;
}
int run(void *p) {
    owns (p as (int32 *))[0..1];
    ensures result == 0 or result == 7;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
