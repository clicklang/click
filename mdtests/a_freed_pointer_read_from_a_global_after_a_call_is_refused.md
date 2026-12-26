# A freed pointer read from a global after a call is refused

`drop` frees `p`, and `g` still holds it. The caller keeps `g` across the call,
so the read afterwards is a freed pointer.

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
fail: use of a pointer into a freed allocation
```
