# A local a loop pass leaves freed is not usable after it

Each pass ends with `z` pointing into the block it freed. After the loop `z`
is a freed pointer, so comparing it is undefined. gcc returns 1 at `-O2`,
not 7.

```c filename=t.c
#include <stdlib.h>
int f(void) {
    int *z = 0;
    int i = 0;
    while (i < 1) {
        int *m = malloc(4);
        if (m == 0) break;
        z = m;
        free(m);
        i = i + 1;
    }
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = z;
    if (z == q) t = q;
    *q = 1;
    if (z == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

```click
verifying "t.c";

int32 f() {
    ensures result == 7;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
}
```

```expect
fail: comparison of two pointers that are not both shown to point to live objects
```
