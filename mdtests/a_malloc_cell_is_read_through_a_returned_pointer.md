# A `malloc` cell is read through a returned pointer

The cell is written through `p` and read through `z`, the same pointer returned
by a call.

```c filename=same.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int f(void) {
    int *p = malloc(8);
    if (!p) return 3;
    int *z = same(p);
    p[0] = 3;
    int t = z[0];
    free(p);
    return t;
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
pass
```
