# A fieldless resource can carry a completion through a call

A fieldless resource is checked by expanding its body on return.
The caller can use the returned completion once it opens that body.

```c filename=completion_plain_package.c
#include <pthread.h>
void *echo(void *p) { return p; }
void keep(pthread_t h) {}
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    keep(h);
    return pthread_join(h, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_plain_package.c";

resource job(h: uint64) {
    owns completion(h);
}

void *echo(void *p) { ensures result == p; }
void keep(pthread_t h) {
    owns job(h);
} by {
    unfold(job(h));
    fold(job(h));
}

int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    fold(job(h));
    step(keep);
    unfold(job(h));
    step(pthread_join);
    have call(pthread_join, 0).completion.result == p by close();
    step();
    close();
}
```

```expect
pass
```
