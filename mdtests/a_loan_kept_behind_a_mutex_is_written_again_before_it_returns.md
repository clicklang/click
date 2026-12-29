# A loan kept behind a mutex is written again before it returns

Another thread may leave the bytes the mutex guards unwritten.

```c filename=a_loan_kept_behind_a_mutex_is_written_again_before_it_returns.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; };
void keep(struct counter *c);
void mm(struct counter *c, int *p) { pthread_mutex_init(&c->mu, 0); pthread_mutex_lock(&c->mu); pthread_mutex_unlock(&c->mu); pthread_mutex_destroy(&c->mu);  }
```

```click
verifying "a_loan_kept_behind_a_mutex_is_written_again_before_it_returns.c";
target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread";
resource Raw(p: int32*) { field t: int32; owns uninitialized(p[0..1]); }
extern void keep(struct counter *c) { owns lifetime: mutex_live(&c->mu); }
void mm(struct counter *c, int32* p) { owns c->mu; requires aligned(&c->mu, 8); owns uninitialized(p[0..1]); } by { let s = fold(Raw(p), { t: 0 }); let { lifetime: l } = step(pthread_mutex_init, { state: s }); step(); step(); step(pthread_mutex_destroy, { lifetime: l }); unfold(s); step_until(function.exit); close(); }
```

```expect
fail: write them again before returning
```
