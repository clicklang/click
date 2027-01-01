# A viewed resource that may hold nothing does not show its pointer live

`part(q, c)` says nothing about `q` when `c` is 0.

```c filename=t.c
#include <stdlib.h>
int f(int *q, int c) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource part(q: int32*, c: int32) { if c != 0 { owns allocation(q, 4); } }

int32 f(int32* q, int32 c) {
    views part(q, c);
    ensures result == 0 or result == 1;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
