# A pointer read before a call under a lock is not usable after the unlock

The worker may take the lock after the unlock and free the block that `x` points
to. Neither the store nor `tick` changed `b->p` while the function held the lock.

```c filename=a_pointer_read_before_a_call_under_a_lock_is_not_usable_after_the_unlock.c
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
void tick(void);
int f(struct box *b, int k, int *e) {
    int u = 0; int *x = 0;
    pthread_mutex_lock(&b->mu);
    x = b->p; e[0] = 1; tick(); 
    pthread_mutex_unlock(&b->mu);
    u = x == 0;
    return u;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_pointer_read_before_a_call_under_a_lock_is_not_usable_after_the_unlock.c";
abstract resource token();
extern void tick() { owns token(); }
resource st(b: struct box*) { field q: int32; owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
extern void renew(struct box* b) { owns s: st(b); }
void* w(void* argument) { owns access: mutex_use(&(argument as (struct box *))->mu, st(argument as (struct box *))); } by {
    step(); step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    step(renew, { s: s });
    step(pthread_mutex_unlock, { access: access, guard: g, state: s });
    step(); close();
}
int32 f(struct box* b, int32 k, int32* e) { owns e[0..1]; owns token(); owns access: mutex_use(&b->mu, st(b)); requires k > 0; ensures 0 == 0; } by {
  step(); step(); step(); step();
  let { guard: g1, state: s1 } = step(pthread_mutex_lock, { access: access });
  unfold(s1); step(); let r1 = fold(st(b), { q: 0 }); step(); step(); 
  step(pthread_mutex_unlock, { access: access, guard: g1, state: r1 });
  step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
