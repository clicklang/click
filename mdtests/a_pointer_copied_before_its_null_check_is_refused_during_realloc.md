# A pointer copied before its null check is refused during realloc

Until the result of `realloc` is tested, the old block may have ended, so `h`
may not be compared. On the failed path it is usable again.

```c filename=t.c
#include <stdlib.h>
int *h;
int f(void) {
    int *p = malloc(4);
    h = p;
    if (!p) return 9;
    int *t = realloc(p, 16);
    int r = h == 0;
    if (!t) { free(p); return r; }
    free(t);
    return r;
}
```

```click
verifying "t.c";
int32 f() {
    owns h;
    ensures 0 <= result;
}
```

```expect
fail: realloc
```
