# A local element lent at an index keeps the fields beside it

Only padding comes back unwritten, whichever element was lent.

```c filename=padding.c
#include <string.h>

struct record { char c; int x; };
void copy(struct record *d, const struct record *s) {
    memcpy(d, s, sizeof(*d));
}

int f(const struct record *s, int i) {
    struct record a[2];
    unsigned char *p = (unsigned char *)(void *)a;
    a[0].c = 1;
    a[0].x = 2;
    a[1].c = 1;
    a[1].x = 2;
    p[1] = 5;
    copy(a + i, s);
    return a[1].x;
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
    requires i == 0;
    ensures result == result;
}
```

```expect
pass
```
