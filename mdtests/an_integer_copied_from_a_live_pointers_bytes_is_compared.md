# An integer copied from a pointer's bytes is compared with a live pointer's

`a` and `b` hold the bytes of two pointers. Each is compared with an integer converted
from a pointer that the contract shows live.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q, int *r, int *o) {
    int *n = make();
    int *p[2];
    p[0] = n;
    p[1] = r;
    uintptr_t a;
    uintptr_t b;
    memcpy(&a, &p[0], sizeof(a));
    memcpy(&b, &p[1], sizeof(b));
    int same = a == (uintptr_t)q;
    int other = b == (uintptr_t)o;
    free(n);
    return same;
}
```

```click
import click::bytes;

verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* q, int32* r, int32* o) {
    views (q as (uint8*))[0..1];
    views (r as (uint8*))[0..1];
    views (o as (uint8*))[0..1];
    ensures 0 == 0;
} by {
    step_until(call(memcpy, 0).entry);
    apply(bytes::defined_pointer(&p[0]));
    have defined(p[0]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(((&p[0] as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes((&a) as (uint8*), at(call(memcpy, 0).entry, (&p[0] as Pointer) as (uint8*)), 8u64));
    apply(bytes::defined_unsigned(&a));
    have defined((&a)[0]) by { close(); }
    step_until(call(memcpy, 1).entry);
    apply(bytes::defined_pointer(&p[1]));
    have defined(p[1]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(((&p[1] as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes((&b) as (uint8*), at(call(memcpy, 1).entry, (&p[1] as Pointer) as (uint8*)), 8u64));
    apply(bytes::defined_unsigned(&b));
    have defined((&b)[0]) by { close(); }
    have separate(statement(7).footprint, memory((&a)[0])) by { close(); }
    have defined((&a)[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
