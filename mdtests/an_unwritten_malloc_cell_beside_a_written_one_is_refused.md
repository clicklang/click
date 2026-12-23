# An unwritten `malloc` cell beside a written one is refused

Only the second cell is written, so the first one has no value to read through
the returned pointer.

```c filename=same.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int f(void) {
    int *p = malloc(8);
    if (!p) return 3;
    int *z = same(p);
    p[1] = 3;
    int t = z[0];
    free(p);
    return 3;
}
```

```click
verifying "same.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 3;
}
```

```expect
fail: read of uninitialized storage
```
