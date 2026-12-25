# A struct assignment may leave padding unwritten

The assignment may copy `*s`'s padding, which nobody promised to write
(C11 6.2.6.1p6).

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
int f(struct record *d, const struct record *s) {
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    *d = *s;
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
