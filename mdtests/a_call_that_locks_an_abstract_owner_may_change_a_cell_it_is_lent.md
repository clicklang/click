# A call that locks an abstract owner may change a cell it is lent

`both` moves `*r` into the pool under the lock and takes it back. The pool may
have changed it, and the contract says nothing about its value.

```c filename=lent_to_locked_pool.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int z; };
void bump(int k);
void put(int *p);
void take(int *p);
void both(struct box *b, int *r) {
    pthread_mutex_lock(&b->mu);
    put(r); bump(1); take(r);
    pthread_mutex_unlock(&b->mu);
}
int f(struct box *b, int *r) {
    pthread_mutex_init(&b->mu, 0);
    both(b, r);
    pthread_mutex_destroy(&b->mu);
    return *r;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "lent_to_locked_pool.c";
abstract resource pool(k: int32);
resource inv(b: struct box*) { field v: int32; owns b->z; fact b->z == v; owns pool(1); }
extern void bump(int32 k) { owns pool(k); }
extern void put(int32* p) { owns pool(1); consumes *p; }
extern void take(int32* p) { owns pool(1); produces *p; }
void both(struct box *b, int32* r) {
    owns u: mutex_use(&b->mu, inv(b));
    owns *r;
    requires separate(memory(*r), memory(b->mu));
    requires separate(memory(*r), memory(b->z));
} by {
    let { guard: g, state: d } = step(pthread_mutex_lock, { access: u });
    unfold(d);
    step(); step(); step(); 
    let n = fold(inv(b), { v: b->z });
    step(pthread_mutex_unlock, { access: u, guard: g, state: n });
    step();
    close();
}
int32 f(struct box *b, int32* r) {
    requires aligned(&b->mu, 8);
    owns bytes: b->mu;
    consumes s: inv(b);
    owns *r;
    requires separate(memory(*r), memory(b->mu));
    requires separate(memory(*r), memory(b->z));
    produces t: type_of(s);
    ensures result == old(*r);
} by {
    let { lifetime: l } = step(pthread_mutex_init, { storage: bytes, state: s });
    step(both, { u: l });
    let { storage: raw, state: t } = step(pthread_mutex_destroy, { lifetime: l });
    step();
    close();
}
```

```expect
fail: result == old(*r)
```
