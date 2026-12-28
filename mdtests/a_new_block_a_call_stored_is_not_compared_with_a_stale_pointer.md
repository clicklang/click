# A new block a call stored is not compared with a pointer that may be stale

`put` is lent the block and may leave its pointer anywhere in `a`.

```c filename=t.c
#include <stdlib.h>
void put(int **a, int *m);
int f(int **a, int *q) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    put(a, m);
    int r = a[1] == q;
    free(m);
    return r;
}
```

```click
verifying "t.c";

extern void put(int32** a, int32* m) {
    owns a[0..2];
    owns allocation(m, 4);
    ensures a[0] == m;
}

int32 f(int32** a, int32* q) {
    owns a[0..2];
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
