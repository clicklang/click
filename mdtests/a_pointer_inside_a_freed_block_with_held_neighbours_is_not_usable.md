# A pointer inside a freed block is not usable beside cells the function holds

`x` is the second element of the block at `b`. The function owns cells further
on, at `x + 7`. They are not part of that block, so `free(b)` still ends the
lifetime of the object `x` points into.

```c filename=t.c
#include <stdlib.h>
int f(int *x, int *b) {
    free(b);
    return x == 0;
}
```

```click
verifying "t.c";
int32 f(int32* x, int32* b) {
    requires x == b + 1;
    consumes allocation(b, 8);
    consumes b[0..2];
    owns (x + 7)[0..2];
    ensures 0 <= result;
}
```

```expect
fail: use of a pointer into a freed allocation
```
