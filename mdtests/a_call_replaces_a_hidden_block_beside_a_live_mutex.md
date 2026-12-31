# A call may replace a hidden block while a mutex is live

`refresh` may free the block `c(x)` hides and return another. The caller owns
every byte of that block beside the mutex, so the block does not hold the mutex.

```c filename=t.c
#include <pthread.h>

struct holder { pthread_mutex_t mu; };

void refresh(int *x);

int f(int *x, struct holder *h) {
    pthread_mutex_init(&h->mu, 0);
    pthread_mutex_lock(&h->mu);
    refresh(x);
    pthread_mutex_unlock(&h->mu);
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..2];
}

extern void refresh(int32* x) {
    owns c(x);
}

int32 f(int32* x, struct holder* h) {
    consumes h->mu;
    requires aligned(&h->mu, 8);
    owns c(x);
    ensures result == 0;
}
```

```expect
pass
```
