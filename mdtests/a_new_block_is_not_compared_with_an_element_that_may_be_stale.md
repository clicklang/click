# A new block is not compared with an element that may hold a stale pointer

Viewing the array says nothing about what its elements point to.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int i) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = n != a[i];
    free(n);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32 i) {
    requires 0 <= i and i < 3;
    views a[0..3];
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
