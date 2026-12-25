# A struct assignment changes padding that was only read

The target's padding byte holds whatever the caller's `q` did, and `f` only
reads it before the assignment. It may still change (C11 6.2.6.1p6).

```c filename=copy.c
#include <string.h>

struct s { char a; int b; };
int f(struct s *d, struct s *e, const unsigned char *q) {
    unsigned char *p = (unsigned char *)(void *)d;
    memcpy(p + 1, q, 3);
    unsigned char old = p[1];
    *d = *e;
    return p[1] == old;
}
```

```click
verifying "copy.c";
int32 f(struct s* d, struct s* e, const uint8* q) {
    views q[0..3];
    owns d[0..1];
    views e[0..1];
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
