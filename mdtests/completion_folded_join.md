# A suspended worker cannot authorize its own join

The worker is still live, but the right is inside the folded job.

```c filename=completion_folded_join.c
#include <pthread.h>
void *echo(void *p) { return p; }
int run(void *p) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    return pthread_join(h, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_folded_join.c";

resource job(h: uint64) {
    field tag: int32;
    owns completion(h);
}

void *echo(void *p) { ensures result == p; }

int run(void *p) {
    ensures result == 0 or result == 1;
} by {
    step();
    let { child: pending } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    let parcel = fold(job(h), { tag: 7 });
    step(pthread_join, { child: pending });
}
```

```expect
fail: no live completion right for this handle
```
