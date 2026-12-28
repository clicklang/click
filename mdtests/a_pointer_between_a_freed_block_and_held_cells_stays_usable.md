# A pointer between a freed block and held cells stays usable

`x` starts a live array at the end of the block at `b`, and the function views
only `x[n]`. `y` is the end of a live array of three elements that stops where
the block at `c` starts. Freeing the blocks leaves both pointers usable.

```c filename=t.c
#include <stdlib.h>
int after(int *x, int *b, int n) {
    free(b);
    return x == 0;
}
int before(int *y, int *c) {
    free(c);
    return y == 0;
}
```

```click
verifying "t.c";
int32 after(int32* x, int32* b, int32 n) {
    requires 1 <= n and n < 9;
    requires x == b + 4;
    consumes allocation(b, 16);
    consumes b[0..4];
    views x[n..n + 1];
    ensures 0 <= result;
}
int32 before(int32* y, int32* c) {
    requires y == c;
    consumes allocation(c, 16);
    consumes c[0..4];
    views (y - 3)[0..3];
    ensures 0 <= result;
}
```

```expect
pass
```
