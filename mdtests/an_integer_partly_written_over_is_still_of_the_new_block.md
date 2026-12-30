# An integer partly written over is still of the new block

`memset` writes one byte of the eight that `n`'s pointer left in `bytes`. The
other seven are still `n`'s, so `b` is an integer made from it.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int *make(void);
int f(int *q) {
    int *n = make();
    unsigned char bytes[8];
    memcpy(bytes, &n, 8);
    memset(bytes + 7, 0, 1);
    uintptr_t b;
    memcpy(&b, bytes, 8);
    int same = b == (uintptr_t)q;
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

int32 f(int32* q) {
    ensures 0 == 0;
} by {
    step_until(call(memcpy, 0).entry);
    apply(bytes::defined_pointer(&n));
    have defined((&n)[0]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((((&n) as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes(((&bytes[0]) as Pointer) as (uint8*), at(call(memcpy, 0).entry, ((&n) as Pointer) as (uint8*)), 8u64));
    step_until(function.exit);
    close();
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
