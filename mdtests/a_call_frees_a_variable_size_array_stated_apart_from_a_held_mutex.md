# A call frees a variable-size array stated apart from a held mutex

The resource `drop` takes owns only the first cell of the block, so ownership does not
show that the mutex is outside it. The stated separation does, and names the array
by its elements while the block's size is written in bytes, `cap * 4`.

```c filename=t.c
#include <pthread.h>
struct box { pthread_mutex_t mu; int v; };
void drop(int *d, int cap);
void f(struct box *b, int *d, int cap) {
    (void)pthread_mutex_lock(&b->mu);
    drop(d, cap);
    (void)pthread_mutex_unlock(&b->mu);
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
    owns allocation(d, cap * 4);
    owns d[0..1];
}

extern void drop(int32* d, int32 cap) { consumes h: buf(d, cap); }

void f(struct box* b, int32* d, int32 cap) {
    owns access: mutex_use(&b->mu, state(b));
    requires 1 <= cap and cap <= 1000;
    requires separate(memory(d[0..cap]), memory(*b));
    consumes h: buf(d, cap);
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
