# A padding byte written at an index is unwritten after a call

The write went to `p[i]`, and `copy` gives that byte back unwritten.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(const struct record *s, int i) {
    struct record a;
    unsigned char *p = (unsigned char *)(void *)&a;
    a.c = 1;
    a.x = 2;
    p[i] = 5;
    copy(&a, s);
    return p[i];
}
```

```click
verifying "padding.c";
void copy(struct record* d, const struct record* s) {
    owns *d;
    views *s;
}
int32 f(const struct record* s, int32 i) {
    views *s;
    requires i == 1;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
