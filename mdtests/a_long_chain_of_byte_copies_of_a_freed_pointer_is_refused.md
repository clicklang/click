# A long chain of byte copies of a freed pointer is refused

`a[8]` is the ninth `memcpy` of `m`. Copies are followed through eight cells.
After more, the pointer counts as freed unless something shows it live or null.

```c filename=t.c
#include <stdlib.h>
#include <string.h>
int f(int **a) {
    int *m = malloc(8);
    if (m == 0) return 0;
    memcpy(&a[0], &m, 8);
    memcpy(&a[1], &a[0], 8);
    memcpy(&a[2], &a[1], 8);
    memcpy(&a[3], &a[2], 8);
    memcpy(&a[4], &a[3], 8);
    memcpy(&a[5], &a[4], 8);
    memcpy(&a[6], &a[5], 8);
    memcpy(&a[7], &a[6], 8);
    memcpy(&a[8], &a[7], 8);
    free(m);
    return a[8] == 0;
}
```

```click
verifying "t.c";

int32 f(int32** a) {
    owns a[0..9];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
