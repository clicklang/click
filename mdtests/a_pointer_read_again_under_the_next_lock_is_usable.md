# A pointer read again under the next lock is usable

After the unlock another thread may free the block that the first read found. The
function locks again, reads the pointer again and uses it before the unlock.

```c filename=a_pointer_read_again_under_the_next_lock_is_usable.c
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
    pthread_mutex_lock(&b->mu);
    x = b->p;
    u = x == 0;
    pthread_mutex_unlock(&b->mu);
    return u;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_pointer_read_again_under_the_next_lock_is_usable.c";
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
  let { guard: g2, state: s2 } = step(pthread_mutex_lock, { access: access });
  unfold(s2); step(); let r2 = fold(st(b), { q: b->p });
  step();
  step(pthread_mutex_unlock, { access: access, guard: g2, state: r2 });
  step_until(function.exit); close(); }
```

```expect
pass
```
