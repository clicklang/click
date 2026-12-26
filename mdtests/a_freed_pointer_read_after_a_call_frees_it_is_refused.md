# A freed pointer read after a call frees it is refused

The callee frees the block. The caller only views `b->p`, so the cell holds the
freed pointer after the call.

```c filename=box.c
#include <stdlib.h>
struct box { int *p; };
void release(int *p) { free(p); }
int f(struct box *b, int *p) {
    release(p);
    int *r = b->p;
    if (r == 0) return 1;
    return 0;
}
```

```click
verifying "box.c";
void release(int32* p) { consumes p[0..1]; consumes allocation(p, 4); }
int32 f(struct box* b, int32* p) {
    views b->p;
    requires b->p == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
fail: use of a pointer into a freed allocation
```
