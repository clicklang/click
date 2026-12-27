# Fold a live completion into a resource

An ordinary resource can hide the right and preserve it across a call. After unfolding, the right still identifies the original child.

```c filename=completion_package.c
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
verifying "completion_package.c";

resource job(h: uint64) {
    field tag: int32;
    owns completion(h);
}

void *echo(void *p) { ensures result == p; }
void keep(pthread_t h) {
    owns task: job(h);
} by {
    unfold(task);
    fold(task);
}

int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    let parcel = fold(job(h), { tag: 7 });
    step(keep, { task: parcel });
    unfold(parcel);
    step(pthread_join);
    have call(pthread_join, 0).completion.result == p by close();
    step();
    close();
}
```

```expect
pass
```
