# `realloc` takes a block the function was given

The block came with its `allocation` from the caller. A failed call leaves the
old block where it was; a successful one moves what it held.

```c filename=given.c
#include <stdlib.h>
char *grow(char *p, int m, int n) {
    char *t;
    if (!(t = (char *)realloc(p, n))) return 0;
    return t;
}
int keep(char *p) {
    char *t;
    p[1] = 4;
    if (!(t = (char *)realloc(p, 16))) { free(p); return 4; }
    int r = t[1];
    free(t);
    return r;
}
int first(int *p) {
    int *t = realloc(p, 16);
    if (!t) { free(p); return 0; }
    int r = t[0];
    free(t);
    return r;
}
```

```click
verifying "given.c";

resource block(p: const char*, n: int32) {
    owns allocation(p, n);
    owns uninitialized(p[0..n]);
}

char* grow(char* p, int32 m, int32 n) {
    requires p != 0;
    requires 0 < m and m <= n;
    consumes block(p, m);
    if result != 0 {
        produces block(result, n);
    }
    if result == 0 {
        produces block(p, m);
    }
} by {
    unfold(block(p, m));
    step();
    step();
    step();
    if t != 0 {
        step_until(function.exit);
        fold(block(result, n));
        close();
    } else {
        step_until(function.exit);
        fold(block(p, m));
        close();
    }
}

int32 keep(char* p) {
    requires p != 0;
    consumes allocation(p, 8);
    consumes p[0..8];
    ensures result == 4;
}

int32 first(int32* p) {
    requires p != 0;
    consumes allocation(p, 8);
    consumes p[0..2];
    ensures result == old(p[0]) or result == 0;
}
```

```expect
pass
```
