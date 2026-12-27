# A mutex locked again may protect a different hidden pointer

Another thread can store a different pointer while the mutex is unlocked.

```c filename=relock.c
#include <pthread.h>
#include <stdint.h>
struct s { pthread_mutex_t mu; int *d; unsigned v; };
int f(struct s *p) {
    pthread_mutex_lock(&p->mu);
    uintptr_t x = (uintptr_t)p->d;
    pthread_mutex_unlock(&p->mu);
    pthread_mutex_lock(&p->mu);
    int c = x == (uintptr_t)p->d;
    pthread_mutex_unlock(&p->mu);
    return c;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "relock.c";

resource inner(p: struct s*) {
    let q: int32* where p->d == q;
    owns p->d;
    owns q[0..1];
}

resource protected_value(p: struct s*) {
    field value: uint32;
    owns p->v;
    fact p->v == value;
    owns inner(p);
}

int32 f(struct s* p) {
    owns u: mutex_use(&p->mu, protected_value(p));
    ensures result == 1;
} by {
    let { guard: g, state: held } = step(pthread_mutex_lock, { access: u });
    unfold(held);
    unfold(inner(p));
    step();
    step();
    fold(inner(p));
    let first = fold(protected_value(p), { value: p->v });
    step(pthread_mutex_unlock, { access: u, guard: g, state: first });
    let { guard: g2, state: held2 } = step(pthread_mutex_lock, { access: u });
    unfold(held2);
    unfold(inner(p));
    step();
    step();
    fold(inner(p));
    let second = fold(protected_value(p), { value: p->v });
    step(pthread_mutex_unlock, { access: u, guard: g2, state: second });
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
