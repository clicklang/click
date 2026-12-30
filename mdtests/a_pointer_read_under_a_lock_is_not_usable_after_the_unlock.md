# A pointer read under a lock is not usable after the unlock

The function reads a pointer while it holds the lock and uses it after the unlock.
The worker may take the lock in between and free the block.

```c filename=a_pointer_read_under_a_lock_is_not_usable_after_the_unlock.c
#include <pthread.h>
#include <stddef.h>
struct box { pthread_mutex_t mu; int *p; };
void renew(struct box *b);
void *w(void *argument) {
    struct box *b = argument;
    pthread_mutex_lock(&b->mu);
    renew(b);
    pthread_mutex_unlock(&b->mu);
    return NULL;
}
int f(struct box *b, int k) {
    int u = 0; int *x = 0;
    pthread_mutex_lock(&b->mu);
    x = b->p;
    pthread_mutex_unlock(&b->mu);
    u = x == 0;
    return u;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_pointer_read_under_a_lock_is_not_usable_after_the_unlock.c";
resource st(b: struct box*) { field q: int32*; owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); fact b->p == q; }
extern void renew(struct box* b) { owns s: st(b); }
void* w(void* argument) { owns access: mutex_use(&(argument as (struct box *))->mu, st(argument as (struct box *))); } by {
    step(); step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    step(renew, { s: s });
    step(pthread_mutex_unlock, { access: access, guard: g, state: s });
    step(); close();
}
int32 f(struct box* b, int32 k) { owns access: mutex_use(&b->mu, st(b)); requires k > 0; ensures 0 == 0; } by {
  step(); step(); step(); step();
  let { guard: g1, state: s1 } = step(pthread_mutex_lock, { access: access });
  unfold(s1); step(); let r1 = fold(st(b), { q: b->p });
  step(pthread_mutex_unlock, { access: access, guard: g1, state: r1 });
  step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
