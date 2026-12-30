# A call frees a variable-size array split where its contents end

`drop` takes a resource that owns the array in two parts, `d[0..len]` and
`d[len..cap]`. They meet at `len`, as the resource itself states, so together
they are the whole block, and the mutex the caller holds and the memory it
keeps are outside it.

```c filename=t.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int v; };
void drop(int *d, int len, int cap);
int f(struct box *b, int *z, int *y, int *d, int len, int cap) {
    (void)pthread_mutex_lock(&b->mu);
    drop(d, len, cap);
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

resource buf(d: int32*, len: int32, cap: int32) {
    field n: int32;
    fact n == cap;
    fact 1 <= cap;
    fact cap <= 1000;
    fact 0 <= len;
    fact len <= cap;
    owns allocation(d, cap * 4);
    owns d[0..len];
    owns d[len..cap];
}

resource cell(y: int32*) { owns y[0..1]; }

extern void drop(int32* d, int32 len, int32 cap) { consumes h: buf(d, len, cap); }

int32 f(struct box* b, int32* z, int32* y, int32* d, int32 len, int32 cap) {
    owns access: mutex_use(&b->mu, state(b));
    owns z[0..1];
    owns cell(y);
    consumes h: buf(d, len, cap);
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
