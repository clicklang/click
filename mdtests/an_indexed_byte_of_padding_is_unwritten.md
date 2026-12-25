# An indexed byte of padding is unwritten

Byte `8 * i + 1` is padding of `s[i]`, whatever `i` is.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
int f(const struct record *s, int i) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[8 * i + 1];
}
```

```click
verifying "padding.c";
int32 f(const struct record* s, int32 i) {
    views s[0..4];
    requires 0 <= i;
    requires i < 4;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
