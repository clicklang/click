# A new block is not compared with the end of another

`e` is the end of `m`. That places it in no object of `n`, which may lie right
after `m`.

```c filename=t.c
#include <stdlib.h>
int *end_of(int *a, int n);
int f(void) {
    int *m = malloc(16);
    if (m == 0) return 0;
    int *e = end_of(m, 4);
    int *n = malloc(4);
    if (n == 0) { free(m); return 0; }
    int r = e == n;
    free(n);
    free(m);
    return r;
}
```

```click
verifying "t.c";

extern int32* end_of(int32* a, int32 n) {
    requires n == 4;
    ensures result == a + n;
}

int32 f() {
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
