# A call shows the whole member, not where it starts

`defined(n->z)` claims that all of `z` lies in the object, so `g` may form its
end. The caller's block holds only `x`: `z` starts at its end.

```c filename=run.c
#include <stdlib.h>

struct b { int x; int z[6]; int w; };

int g(struct b *n) {
    int *q = n->z + 6;
    return 0;
}

int f(void) {
    struct b *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    g(n);
    free(n);
    return 0;
}
```

```click
verifying "run.c";

int32 g(struct b* n) {
    requires defined(n->z);
    ensures result == 0;
}

int32 f() {
    ensures result == 0;
}
```

```expect
fail: `defined(n->z)`
```
