# A call frees a variable-size array beside a held mutex

`drop` takes a resource that owns the whole array `d[0..cap]`, whose size is written
`cap * 4`. The caller owned all of it, so the mutex it holds, the cell and the
resource it keeps are all outside the freed block.

```c filename=t.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int v; };
void drop(int *d, int cap);
int f(struct box *b, int *z, int *y, int *d, int cap) {
    (void)pthread_mutex_lock(&b->mu);
    drop(d, cap);
    (void)pthread_mutex_unlock(&b->mu);
    return z[0] == 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";

resource state(b: struct box*) {
    field n: int32;
    owns b->v;
    fact b->v == n;
}

resource buf(d: int32*, cap: int32) {
    field n: int32;
    fact n == cap;
    owns allocation(d, cap * 4);
    owns d[0..cap];
}

resource cell(y: int32*) { owns y[0..1]; }

extern void drop(int32* d, int32 cap) { consumes h: buf(d, cap); }

int32 f(struct box* b, int32* z, int32* y, int32* d, int32 cap) {
    owns access: mutex_use(&b->mu, state(b));
    owns z[0..1];
    owns cell(y);
    requires 1 <= cap and cap <= 1000;
    consumes h: buf(d, cap);
    ensures 0 == 0;
} by {
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    step(drop, { h: h });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: held });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
