# A copy from a pointer loaded twice leaves padding unwritten

The copy's source is `p` under a name only the shared cell makes equal, so the
copy hands on padding nobody wrote.

```c filename=padding.c
#include <string.h>

struct s { char a; int b; };

int f(struct s *d, struct s *p, struct s *z, struct s **o, struct s **oo) {
    unsigned char *u = (unsigned char *)(void *)d;
    memcpy(d, z, 8);
    return u[1];
}
```

```click
verifying "padding.c";
int32 f(struct s* d, struct s* p, struct s* z, struct s** o, struct s** oo) {
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    views p[0..1];
    owns d[0..1];
    ensures result == result;
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
