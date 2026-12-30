# A call frees a block owned whole while a mutex is held

Initializing a mutex gives up the ownership of its storage. The caller owned
every byte of `d`, so the held mutex is not in it.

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
    owns *p;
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
pass
```
