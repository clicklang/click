# An unwritten part of a buffer given back whole is not read

`sub` returns the bytes from `b + i` on unwritten, though `f` had stored one there.

```c filename=t.c
#include <stdint.h>
void sub(unsigned char *d, uint64_t n);
int f(unsigned char *b, uint64_t i, uint64_t k, uint64_t n) {
    b[i] = 1;
    sub(b + i, k);
    return b[i];
}
```

```click
verifying "t.c";

extern void sub(uint8* d, uint64 n) {
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
}

int32 f(uint8* b, uint64 i, uint64 k, uint64 n) {
    requires i <= n and i != n;
    requires 0u64 < k;
    requires k <= n - i;
    consumes uninitialized(b[0..n]);
}
```

```expect
fail: read of uninitialized storage
```
