# `realloc` does not copy an object beside the block

The function also owns `p[3]`, which lies past the end of the eight-byte block.
`realloc` copies the block alone, so `t[3]` is unwritten.

```c filename=beside.c
#include <stdlib.h>
int f(int *p) {
    p[3] = 9;
    int *t = realloc(p, 16);
    if (!t) { free(p); return 0; }
    int r = t[3];
    free(t);
    return r;
}
```

```click
verifying "beside.c";

int32 f(int32* p) {
    requires p != 0;
    consumes allocation(p, 8);
    consumes p[0..2];
    owns p[3];
    ensures result == 9 or result == 0;
}
```

```expect
fail: read of uninitialized storage
```
