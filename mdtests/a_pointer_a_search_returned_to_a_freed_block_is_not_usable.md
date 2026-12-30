# A pointer a search returned to a freed block is not usable

Every place the contract of `find` allows is in the block of `m`, which is freed.

```c filename=t.c
#include <stdlib.h>

int *find(int *a, int n);

int f(void) {
    int *m = malloc(12);
    if (m == 0) return 0;
    int *e = find(m, 3);
    free(m);
    return e == 0;
}
```

```click
verifying "t.c";

extern int32* find(int32* a, int32 n) {
    requires 0 < n;
    ensures exists (k: int32) { 0 <= k and k < n and result == a + k };
}

int32 f() { ensures 0 <= result; }
```

```expect
fail: use of a pointer into a freed allocation
```
