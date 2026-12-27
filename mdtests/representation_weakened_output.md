# A raw byte copy cannot keep the previous initialization through a weaker summary

```c filename=lost.c
#include <string.h>
void weak(unsigned char *d, const unsigned char *s, size_t n) {
    memcpy(d, s, n);
}
int example(void) {
    unsigned char s, d = 1;
    weak(&d, &s, 1);
    return d;
}
```

```click
verifying "lost.c";
void weak(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures true;
}
int32 example() { ensures true; }
```

```expect
fail: read of uninitialized storage
```
