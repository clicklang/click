# A fieldless resource can carry a completion through a call

The wrapper owns a writable cell and a completion. The helper updates the
cell and returns the folded resource. Its caller opens the resource to
recover the bound on the cell and collect the original worker.

```c filename=completion_plain_package.c
#include <pthread.h>
void *echo(void *p) { return p; }
void keep(pthread_t h, int *cell) { *cell = 9; }
int run(void *p, int *cell) {
    pthread_t h;
    if (pthread_create(&h, 0, echo, p) != 0) return 1;
    keep(h, cell);
    return pthread_join(h, 0);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "completion_plain_package.c";

resource job(h: uint64, cell: int32*) {
    owns *cell;
    owns completion(h);
    fact 0 <= *cell;
}

void *echo(void *p) { ensures result == p; }
void keep(pthread_t h, int *cell) {
    owns job(h, cell);
} by {
    unfold(job(h, cell));
    step();
    fold(job(h, cell));
}

int run(void *p, int *cell) {
    owns *cell;
    requires *cell == 2;
    ensures 0 <= *cell;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    fold(job(h, cell));
    step(keep);
    unfold(job(h, cell));
    step(pthread_join);
    have call(pthread_join, 0).completion.result == p by close();
    step();
    close();
}
```

```expect
pass
```
