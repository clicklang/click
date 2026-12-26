# A call returns the allocation it was given beside a kept one

`keep` returns the allocation it was given, so nothing is freed and `s`, which
equals `r`, stays usable beside the allocation of `p` the caller keeps.

```c filename=t.c
#include <stdlib.h>
int *keep(int *x) { *x = 7; return x; }
int f(int **a, int *p, int *r, int *s) {
    int *t = keep(r);
    int x = 0;
    if (s == t) x = *s;
    free(t);
    return x;
}
```

```click
verifying "t.c";
int32* keep(int32* x) {
    owns x[0..1];
    consumes allocation(x, 4);
    produces allocation(result, 4);
    ensures result == x;
    ensures x[0] == 7;
}
int32 f(int32** a, int32* p, int32* r, int32* s) {
    views a[0];
    owns p[0..1];
    owns allocation(p, 4);
    consumes r[0..1];
    consumes allocation(r, 4);
    requires s == r;
    ensures result == 7;
}
```

```expect
pass
```
