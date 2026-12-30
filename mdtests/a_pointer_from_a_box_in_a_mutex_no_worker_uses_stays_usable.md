# A pointer from a box in a mutex no worker uses stays usable

The function made the mutex and no other thread uses it, so nothing frees the block
while the mutex holds the box.

```c filename=a_pointer_from_a_box_in_a_mutex_no_worker_uses_stays_usable.c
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
int f(struct box *b) {
    pthread_t a; int u = 0; int *x = b->p;
    pthread_mutex_init(&b->mu, 0);
    pthread_mutex_lock(&b->mu);
    x = b->p;
    pthread_mutex_unlock(&b->mu);
    pthread_mutex_destroy(&b->mu);
    u = x == 0;
    return u;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_pointer_from_a_box_in_a_mutex_no_worker_uses_stays_usable.c";
resource st(b: struct box*) { field q: int32*; owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); fact b->p == q; }
extern void renew(struct box* b) { owns s: st(b); }
void* w(void* argument) { owns access: mutex_use(&(argument as (struct box *))->mu, st(argument as (struct box *))); } by {
    step(); step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    step(renew, { s: s });
    step(pthread_mutex_unlock, { access: access, guard: g, state: s });
    step(); close();
}
int32 f(struct box* b) { owns b->mu; requires aligned(&b->mu, 8); consumes s: st(b); produces s2: st(b); ensures 0 == 0; } by {
  step(); step(); step(); step();
  unfold(s); step(); let t = fold(st(b), { q: b->p });
  let { lifetime: life } = step(pthread_mutex_init, { state: t });
  let { guard: g, state: s1 } = step(pthread_mutex_lock, { access: life });
  unfold(s1); step(); let r1 = fold(st(b), { q: b->p });
  step(pthread_mutex_unlock, { access: life, guard: g, state: r1 });
  let { state: s2 } = step(pthread_mutex_destroy, { lifetime: life });
  step();
  step_until(function.exit); close(); }
```

```expect
pass
```
