# An inner struct assignment changes its padding

Only the inner object is assigned, and its padding may change with it.

```c filename=copy.c
#include <string.h>

struct s { char a; int b; };
struct outer { int n; struct s x; };
int f(struct outer *d, struct outer *e, const unsigned char *q) {
    unsigned char *p = (unsigned char *)(void *)d;
    memcpy(p + 5, q, 3);
    unsigned char old = p[5];
    d->x = e->x;
    return p[5] == old;
}
```

```click
verifying "copy.c";
int32 f(struct outer* d, struct outer* e, const uint8* q) {
    views q[0..3];
    owns d[0..1];
    views e[0..1];
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
