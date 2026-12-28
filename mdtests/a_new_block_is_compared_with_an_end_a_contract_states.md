# A new block is compared with an end a contract states

The contract places `e` at `m + 4`, in the same live block, so `e` was not kept
from a freed one and the comparison is defined.

```c filename=t.c
#include <stdlib.h>
int *end_of(int *a, int n);
int f(void) {
    int *m = malloc(16);
    if (m == 0) return 0;
    int *e = end_of(m, 4);
    int r = e == m;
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
pass
```
