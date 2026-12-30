# A pointer is not usable after a call that locks its box

The callee takes the lock and may free the block in the box. A pointer the caller
saved from the box before is not usable after the call.

```c filename=a_pointer_is_not_usable_after_a_call_that_locks_its_box.c
#include <pthread.h>
#include <stddef.h>
struct box { pthread_mutex_t mu; int *p; };
void renew(struct box *b);
void sub(struct box *b) { pthread_mutex_lock(&b->mu); renew(b); pthread_mutex_unlock(&b->mu); }
void *w(void *argument) {
    struct box *b = argument;
    pthread_mutex_lock(&b->mu);
    renew(b);
    pthread_mutex_unlock(&b->mu);
    return NULL;
}
int f(struct box *b, int k) {
    int u = 0; int *x = b->p;
    pthread_mutex_init(&b->mu, 0);
    sub(b);
    u = x == 0;
    pthread_mutex_destroy(&b->mu);
    return u;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_pointer_is_not_usable_after_a_call_that_locks_its_box.c";
resource st(b: struct box*) { field q: int32*; owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); fact b->p == q; }
extern void renew(struct box* b) { owns s: st(b); }
void sub(struct box* b) { owns access: mutex_use(&b->mu, st(b)); } by {
  let { guard: g, state: s } = step(pthread_mutex_lock, { access: access }); step(renew, { s: s }); step(pthread_mutex_unlock, { access: access, guard: g, state: s }); step(); close(); }
void* w(void* argument) { owns access: mutex_use(&(argument as (struct box *))->mu, st(argument as (struct box *))); } by {
    step(); step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    step(renew, { s: s });
    step(pthread_mutex_unlock, { access: access, guard: g, state: s });
    step(); close();
}
int32 f(struct box* b, int32 k) { owns b->mu; requires aligned(&b->mu, 8); consumes s: st(b); produces s2: st(b); ensures 0 == 0; } by {
  step(); step(); step(); unfold(s); step(); let t = fold(st(b), { q: b->p });
  let { lifetime: life } = step(pthread_mutex_init, { state: t });
  step(sub, { access: life });
  step();
  let { state: s2 } = step(pthread_mutex_destroy, { lifetime: life });
  step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
