# A freed neighbour does not hide the freed block a pointer lies in

Both freed blocks are a constant distance from `x`. Only the second holds it.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *y, int *w) {
    free(y);
    free(w);
    return x == 0;
}
```

```click
verifying "t.c";

int32 f(int32* x, int32* y, int32* w) {
    requires y == x - 2;
    requires w == x - 1;
    consumes y[0..1];
    consumes allocation(y, 4);
    consumes w[0..2];
    consumes allocation(w, 8);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
