# A write does not survive a mutex that took its resource

Another thread may hold `cell(&x)` before the mutex gives it back, and its body
does not say that the byte is written.

```c filename=t.c
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
struct holder { pthread_mutex_t mu; int *q; };
void put(struct holder *h) { pthread_mutex_lock(&h->mu); *h->q = 5; pthread_mutex_unlock(&h->mu); }
int one(struct holder *h) { int x; x = 1; h->q = &x; pthread_mutex_init(&h->mu, 0); put(h); pthread_mutex_destroy(&h->mu); return x; }
```

```click
target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
resource cell(q: int32*) { field v: int32; owns uninitialized(*q); fact v == 1; }
void put(struct holder* h) { owns h->q; ensures h->q == old(h->q); owns access: mutex_use(&h->mu, cell(h->q)); } by { let { guard: g, state: s } = step(pthread_mutex_lock, { access: access }); unfold(s); step(); let r = fold(cell(h->q), { v: 1 }); step(pthread_mutex_unlock, { access: access, guard: g, state: r }); step(); close(); }
int32 one(struct holder* h) { owns h->mu; owns h->q; requires aligned(&h->mu, 8); ensures result == result; } by { step(); step(); step(); let i = fold(cell(&x), { v: 1 }); let { lifetime: l } = step(pthread_mutex_init, { state: i }); step(put, { access: l }); step(pthread_mutex_destroy, { lifetime: l }); unfold(i); step(); close(); }
```

```expect
fail: read of uninitialized storage
```
