# A forwarding call must copy the source it promises

Both sources are readable, but the actual call uses the other view.

```c filename=wrong.c
#include <string.h>
void wrong(unsigned char *dst, const unsigned char *a, const unsigned char *b, size_t n) {
    memcpy(dst, b, n);
}
```

```click
verifying "wrong.c";
void wrong(uint8* dst, const uint8* a, const uint8* b, uint64 n) {
    requires n == 0u64 implies dst != 0;
    requires n == 0u64 implies b != 0;
    views uninitialized(a[0..n]);
    views uninitialized(b[0..n]);
    owns uninitialized(dst[0..n]);
    ensures representation(dst[0..n]) == old(representation(a[0..n]));
}
```

```expect
fail: `ensures representation(dst, 0, n) == old(representation(a, 0, n))` failed
```
