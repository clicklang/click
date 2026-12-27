# A pointer to a consumed block is not usable once the returned block is freed

`rep` frees its block or returns it. Freeing what it returned ends the block either way.

```c filename=t.c
#include <stdlib.h>
int *rep(int *x);
void drop(int *x);
int f(int *d) {
    int *w = d;
    int u = 0;
    d = rep(d);
    free(d);
    u = w == 0;
    return u;
}
```

```click
verifying "t.c";

extern int32* rep(int32* x) {
    requires x != 0;
    consumes x[0..1];
    consumes allocation(x, 4);
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop(int32* x) {
    requires x != 0;
    consumes x[0..1];
    consumes allocation(x, 4);
}

int32 f(int32* d) {
    requires d != 0;
    consumes d[0..1];
    consumes allocation(d, 4);
    ensures true;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
