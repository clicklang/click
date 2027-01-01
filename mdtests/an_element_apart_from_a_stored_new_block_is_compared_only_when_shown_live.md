# An element apart from a stored new block is compared only when it is shown to be live

`1 < k` shows that `a[k]` is neither cell that holds the new block. It may still
be a pointer to a block that was freed before the call to `f`.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int *z = a[0];
    int *y = a[1];
    a[0] = m;
    a[1] = m;
    m[0] = 3;
    int d = a[k] == q;
    a[0] = z;
    a[1] = y;
    free(m);
    return d;
}
int g(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int *z = a[0];
    a[0] = m;
    a[0] = z;
    int d = a[k] == q;
    free(m);
    return d;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires 1 < k and k < 4;
    ensures result == 0 or result == 1;
}

int32 g(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
