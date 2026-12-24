# Unwritten malloc storage read through a returned pointer is refused

`q` equals `p`, and `malloc` leaves `p[1]` unwritten.

```c filename=t.c
#include <stdlib.h>
int *same(int *p) {
    return p;
}
int f(void) {
    int *p = malloc(8);
    if (!p) return 1;
    int *q = same(p);
    int r = q[1];
    free(p);
    int k = 0;
    if (r < 1000) k = k + 1;
    if (r >= 1000) k = k + 1;
    return k;
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
