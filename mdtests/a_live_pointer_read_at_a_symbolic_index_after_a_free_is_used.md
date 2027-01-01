# A live pointer read at a symbolic index after a free is used

`a[i]` is not `p`, so it stays usable after `free(p)`, and so is a cell the
function overwrites after the free.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int i, int *p, int *r) {
    free(p);
    int live = a[i] == r;
    a[i] = 0;
    return a[i] == 0;
}
```

```click
verifying "t.c";
int32 f(int32** a, int32 i, int32* p, int32* r) {
    owns a[0..3];
    requires 0 <= i and i < 3;
    requires a[i] == r;
    views r[0..1];
    requires separate(memory(a[0..3]), memory(p[0..1]));
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 1;
} by {
    have separate(memory(a[i]), memory(p[0..1])) by { close(); }
    step();
    have a[i] == r by { close(); }
    have viewable(a[i][0..1]) by { rewrite(a[i], r); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
