# A viewed cell keeps its pointer across a free

The block freed is not the one `b->p` points to, so the pointer read after the
free is usable and equals the one read before it.

```c filename=box.c
#include <stdlib.h>
struct box { int *p; };
int f(struct box *b, int *p) {
    int *before = b->p;
    free(p);
    int *after = b->p;
    if (after == before) return 1;
    return 0;
}
```

```click
verifying "box.c";
int32 f(struct box* b, int32* p) {
    views b->p;
    views b->p[0..1];
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 1;
}
```

```expect
pass
```
