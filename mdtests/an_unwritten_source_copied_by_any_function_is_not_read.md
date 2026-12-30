# An unwritten source copied by any function is not read

`a.x` was never written, so neither is its copy.

```c filename=t.c
#include <stdint.h>
void mymemcpy(void *d, const void *s, uint64_t n);
struct S { char c; int x; };
int f(void) {
    struct S a;
    struct S b;
    a.c = 1;
    mymemcpy(&b, &a, sizeof(struct S));
    return b.x;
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

int32 f() {
    ensures 0 == 0;
} by {
    step_until(call(mymemcpy, 0).entry);
    step();
    apply(bytes::representation_part(((&b) as Pointer) as (uint8*), at(call(mymemcpy, 0).entry, ((&a) as Pointer) as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(&b.x));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
