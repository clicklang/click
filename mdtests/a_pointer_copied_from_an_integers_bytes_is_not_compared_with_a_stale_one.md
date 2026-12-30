# A pointer copied from an integer's bytes is not compared with a stale one

`p` holds the bytes of an integer made from the new block's pointer, so it may
be that pointer, although no pointer was ever copied into it. No law makes a
pointer of an integer's written bytes, so `p` is not shown to hold one and the
comparison is not reached.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q, int c) {
    int *n = make();
    uintptr_t i = (uintptr_t)n;
    int *p;
    memcpy(&p, &i, sizeof(p));
    int z = 0;
    if (c) {
        z = 1;
    }
    int same = p == q;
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

int32 f(int32* q, int32 c) {
    ensures 0 == 0;
} by {
    step_until(call(memcpy, 0).entry);
    apply(bytes::defined_unsigned(&i));
    have defined((&i)[0]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((((&i) as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes(((&p) as Pointer) as (uint8*), at(call(memcpy, 0).entry, ((&i) as Pointer) as (uint8*)), 8u64));
    apply(bytes::decode_pointer(&p));
    have defined((&p)[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `defined((&p)[0])`
```
