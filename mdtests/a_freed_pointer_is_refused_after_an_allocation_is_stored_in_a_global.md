# A freed pointer is refused after an allocation is stored in a global

`a[i]` holds `p`, and neither `free(p)` nor `h = malloc(4)` writes it. The read
after both is a freed pointer.

```c filename=t.c
#include <stdlib.h>
int *h;
int f(int **a, int i, int *p) {
    free(p);
    h = malloc(4);
    int r = a[i] == 0;
    int *t = h;
    if (t) free(t);
    return r;
}
```

```click
verifying "t.c";
int32 f(int32** a, int32 i, int32* p) {
    views a[0..3];
    requires 0 <= i and i < 3;
    requires a[i] == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    owns h;
    ensures 0 <= result;
}
```

```expect
fail: use of a pointer into a freed allocation
```
