# An integer copied by any function is not compared with a stale one

`b` and `d` hold the bytes of `n`, so each is an integer made from the new block's
pointer, whichever function copied them.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
void mymemcpy(void *d, const void *s, unsigned long n);
int *make(void);
int f(int *q) {
    int *n = make();
    uintptr_t b;
    mymemcpy(&b, &n, sizeof(b));
    uintptr_t d;
    mymemcpy(&d, &b, sizeof(d));
    int same = d == (uintptr_t)q;
    free(n);
    return same;
}
```

```click
import click::bytes;

verifying "t.c";

extern void mymemcpy(uint8 d[], const uint8 s[], uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* q) {
    ensures 0 == 0;
} by {
    step_until(call(mymemcpy, 0).entry);
    apply(bytes::defined_pointer(&n));
    have defined((&n)[0]) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((((&n) as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::copied_bytes(((&b) as Pointer) as (uint8*), at(call(mymemcpy, 0).entry, ((&n) as Pointer) as (uint8*)), 8u64));
    apply(bytes::defined_unsigned(&b));
    have defined((&b)[0]) by { close(); }
    step_until(call(mymemcpy, 1).entry);
    apply(bytes::decode_unsigned(&b));
    have defined((&b)[0]) by { close(); }
    step();
    apply(bytes::decode_unsigned(&d));
    have defined((&d)[0]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: use together of integers made from a new allocation and from a pointer that is not shown to point to a live object
```
