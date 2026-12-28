# Numeric equality alone cannot restore a copied pointer

```c filename=copy.c
#include <string.h>
void copy(size_t n, const unsigned char *s, unsigned char *d) {
    memcpy(d, s, n);
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    copy(sizeof(p), (const unsigned char *)(void *)&p, (unsigned char *)(void *)&q);
    return *q;
}
```

```click
verifying "copy.c";
void copy(uint64 n, const uint8* s, uint8* d) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures click::bytes::equal(d, 0u64, old(s), 0u64, n);
}
int32 example() {
    ensures result == 42;
}
```

```expect
fail: read of uninitialized storage
```
