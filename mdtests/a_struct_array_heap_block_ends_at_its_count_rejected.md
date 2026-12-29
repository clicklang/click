# A struct array on the heap ends at its count

`p[n]` is one past the last struct, so `p[n].a + 1` is outside the block.

```c filename=run.c
#include <stdlib.h>
struct c { int a[6]; };
int f(int n, int i) {
    struct c *p = malloc(n * sizeof(struct c));
    if (p == 0) return 0;
    int *q = p[i].a + 1;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n, int32 i) {
    requires 1 <= n and n <= 1000;
    requires i == n;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
