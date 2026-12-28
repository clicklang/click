# An element a helper fills in a loop is not usable after the loop frees it

`set` may write the whole array, and its contract says that `a[k]` holds the
pointer it is given. Each pass frees that block, so `a[k]` is stale after the
loop.

```c filename=t.c
#include <stdlib.h>
int *make(void);
void set(int **a, int n, int k, int *x);
int f(int **a, int n, int k) {
    int i = 0;
    while (i < 3) {
        int *m = make();
        set(a, n, k, m);
        free(m);
        i = i + 1;
    }
    return a[k] == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern void set(int32** a, int32 n, int32 k, int32* x) {
    requires 0 <= k and k < n;
    owns a[0..n];
    ensures a[k] == x;
}

int32 f(int32** a, int32 n, int32 k) {
    requires 0 <= k and k < n;
    owns a[0..n];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        owns a[0..n];
        owns i;
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
