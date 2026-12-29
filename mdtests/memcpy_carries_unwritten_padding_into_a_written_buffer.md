# `memcpy` carries unwritten padding over written bytes

`d` had a written byte where the copy puts `s`'s padding.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };

int f(struct record *d, const struct record *s) {
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    memcpy(d, s, sizeof(*d));
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
