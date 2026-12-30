# A padding byte copied by any function is not shown written

Bytes 1 to 3 of `a` are padding and were never written. The copy hands them on as
they were, so byte 1 of `b` may not be read.

```c filename=t.c
#include <stdint.h>
void mymemcpy(void *d, const void *s, uint64_t n);
struct S { char c; int x; };
unsigned char f(int v) {
    struct S a;
    struct S b;
    a.c = 1;
    a.x = v;
    mymemcpy(&b, &a, sizeof(struct S));
    unsigned char *p = (unsigned char *)(void *)&b;
    return p[1];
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

uint8 f(int32 v) {
    ensures 0 == 0;
} by {
    step_until(call(mymemcpy, 0).entry);
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
