# Pointers compared equal share their place in a freed block

The block is written from `d`, and only the two comparisons together put `a` in it.

```c filename=t.c
#include <stdlib.h>
int f(int *a, int *c, int *d) {
    if (a == c && c == d) {
        free(d - 1);
        return a == 0;
    }
    free(d - 1);
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32* a, int32* c, int32* d) {
    requires viewable(a[0..1]);
    requires viewable(c[0..1]);
    requires viewable(d[0..1]);
    consumes (d - 1)[0..4];
    consumes allocation(d - 1, 16);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
