# A byte copy of a pointer is not compared while its `realloc` is undecided

`memcpy` left a copy of `m` in `a[1]`. Until `t` is compared with null, `m` may be
freed, and so may its copy.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int f(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[1], &m, 8);
    int *t = realloc(m, 16);
    int r = a[1] == 0;
    if (t == 0) { free(m); return r; }
    free(t);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32** a) {
    owns a[0..4];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a block that `realloc` may have freed
```
