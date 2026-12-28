# A resource held at least once shows its pointer live

`cell(q)` owns `*q`, so a positive count of it shows that `q` is not stale.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int same(int *q, int count) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
int32 same(int32* q, int32 count) {
    requires 1 <= count;
    owns count of cell(q);
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
