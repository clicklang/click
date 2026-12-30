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
import click::separation;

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
    apply(bytes::copied_bytes(bytes, at(call(memcpy, 0).entry, ((&n) as Pointer) as (uint8*)), 8u64));
    step();
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(bytes[k]) } by {
        intro() {
            intro() {
                instantiate(at(call(memset, 0).entry, forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined(bytes[k]) }), k);
                if k == 7u64 {
                    instantiate((0u64..1u64).all(|j| { defined((bytes + 7)[j]) and (bytes + 7)[j] == (0 as uint8) }), 0u64);
                    have bytes + k == bytes + 7 by { close(); }
                    close();
                } else {
                    have 7u64 != k by { close(); }
                    apply(separation::separate_elements(bytes, 7u64, k));
                    have separate(call(memset, 0).footprint, memory(bytes[k])) by { close(); }
                    close();
                }
            }
        }
    }
    step_until(call(memcpy, 1).entry);
    step();
    apply(bytes::copied_bytes(((&b) as Pointer) as (uint8*), at(call(memcpy, 1).entry, bytes), 8u64));
    apply(bytes::defined_unsigned(&b));
    have defined((&b)[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
