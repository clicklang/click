# A field still holds a pointer after a call frees its block

`release` frees the block and cannot write `b->p`, so the field still holds `p`, which is not null.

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
    requires p != 0;
    ensures result == 0;
}
```

```expect
pass
```
