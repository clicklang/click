# A block sized for a header and `n` cells holds the cells' positions

```c filename=run.c
#include <stdlib.h>
struct h { int len; int d[6]; };
int f(int n, int i) {
    struct h *p = malloc(4 + n * 4);
    if (p == 0) return 0;
    int *q = p->d + 1;
    int *r = p->d + i;
    free(p);
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 n, int32 i) {
    requires 1 <= n and n <= 6;
    requires 0 <= i and i < n;
    ensures result == 0;
}
```

```expect
pass
```
