# Pointers compared equal share their place past a freed block

The comparisons put `a` one element past the end of the block.

```c filename=t.c
#include <stdlib.h>
int f(int *a, int *c, int *d) {
    if (a == c && c == d) {
        free(d - 5);
        return a == 0;
    }
    free(d - 5);
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32* a, int32* c, int32* d) {
    views a[0..1];
    views c[0..1];
    views d[0..1];
    consumes (d - 5)[0..4];
    consumes allocation(d - 5, 16);
    ensures 0 == 0;
}
```

```expect
pass
```
