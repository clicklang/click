# A copy over a freed pointer replaces it under an equal index

The freed pointer was stored in `a[1]`, and the copy writes `a[k]` with `k == 1`:
the cell no longer holds it when it is read.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int replaced(int **a, int *q, int k) {
    int *m = malloc(4);
    a[1] = m;
    if (m == 0) return 0;
    free(m);
    memcpy(&a[k], &q, 8);
    return a[1] == 0;
}
```

```click
verifying "t.c";
int32 replaced(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires k == 1;
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
