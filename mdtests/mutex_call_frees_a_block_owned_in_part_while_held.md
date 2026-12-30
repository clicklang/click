# A call frees a block owned in part while a mutex is held

`holder_at` does not own the mutex's bytes, so `d` may be the holder of the held
mutex.

```c filename=t.c
#include <pthread.h>
struct holder { long prefix; pthread_mutex_t mu; };
void drop(struct holder *x);
void f(struct holder *h, struct holder *d) {
    drop(d);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource holder_at(p: struct holder*) {
    field v: int32;
    owns allocation(p, sizeof(struct holder));
    owns p->prefix;
}
extern void drop(struct holder* x) { consumes gone: holder_at(x); }
void f(struct holder* h, struct holder* d) {
    owns mutex_guard(&h->mu);
    consumes gone: holder_at(d);
} by {
    step(drop, { gone: gone });
    step_until(function.exit);
    close();
}
```

```expect
fail: initialized mutex storage must remain live
```
