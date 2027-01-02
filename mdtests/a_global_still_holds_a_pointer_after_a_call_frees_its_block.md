# A global still holds a pointer after a call frees its block

`drop` frees the block and cannot write `g`, so `g` still holds `p` and may be compared with null.

```c filename=t.c
#include <stdlib.h>
int *g;
void drop(int *x) { free(x); }
int f(int *p) {
    drop(p);
    return g == 0;
}
```

```click
verifying "t.c";
void drop(int32* x) {
    consumes x[0..1];
    consumes allocation(x, 4);
}
int32 f(int32* p) {
    views g;
    requires g == p;
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures 0 <= result;
}
```

```expect
pass
```
