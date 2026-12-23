# `calloc`'s zeros end at a write beside a returned pointer

`id` promises `q == p`, so `put(q + 1)` writes `p[1]`, which is 7 afterwards.
Knowing which allocation `q` points into does not keep that allocation's
zeros.

```c filename=beside.c
#include <stdlib.h>
int *id(int *p) { return p; }
void put(int *a) { *a = 7; }
int f(void) {
    int *p = calloc(2, 4);
    if (!p) return 0;
    int *q = id(p);
    put(q + 1);
    int r = p[1];
    free(p);
    return r;
}
```

```click
verifying "beside.c";
int32* id(int32* p) { ensures result == p; }
void put(int32* a) { owns *a; ensures *a == 7; }
int32 f() { ensures result == 0; }
```

```expect
fail: unclosed goal
```
