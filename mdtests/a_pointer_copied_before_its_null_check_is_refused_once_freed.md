# A pointer copied before its null check is refused once freed

`h` gets the result of `malloc` before `t` is tested. On the path where the
allocation succeeded, `h` still points to the block that `free(t)` ends.

```c filename=t.c
#include <stdlib.h>
int *h;
int f(void) {
    int *t = malloc(4);
    h = t;
    if (!t) return 9;
    free(t);
    return h == 0;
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
fail: use of a pointer into a freed allocation
```
