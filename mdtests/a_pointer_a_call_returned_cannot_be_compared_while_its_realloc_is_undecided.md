# A pointer a call returned cannot be compared while its realloc is undecided

`same` returns its argument, so `k` is `p`. Until the result of `realloc` is
tested, `p` may have been freed.

```c filename=t.c
#include <stdlib.h>
int *same(int *q);
int f(void) {
    int *p = malloc(8);
    if (!p) return 0;
    int *k = same(p);
    int *t = realloc(p, 16);
    int r = k == 0;
    if (!t) { free(p); return r; }
    free(t);
    return r;
}
```

```click
verifying "t.c";

extern int32* same(int32* q) { ensures result == q; }

int32 f() { ensures 0 <= result; }
```

```expect
fail: use of a pointer into a block that `realloc` may have freed
```
