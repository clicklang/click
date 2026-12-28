# A new block is not compared with a global that may hold a stale pointer

Viewing the global says nothing about what it points to.

```c filename=t.c
#include <stdlib.h>
static int *g;
int f(void) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = g == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f() {
    views g;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
