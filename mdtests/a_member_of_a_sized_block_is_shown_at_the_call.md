# A block that holds a member shows it at the call

A block may end where the member does (`exact`), and an element of a counted
block holds its members, the last one included (`counted`). A program may still
use the part of a trailing array that its block holds (`tail`).

```c filename=run.c
#include <stdlib.h>

struct b { int x; int z[6]; int w; };

int g(struct b *n) {
    int *q = n->z + 6;
    return 0;
}

int last(struct b *n) {
    int *q = &n->w + 1;
    return 0;
}

int exact(void) {
    struct b *n = malloc(28);
    if (n == 0) {
        return 0;
    }
    g(n);
    free(n);
    return 0;
}

int counted(int n, int i) {
    struct b *p = malloc(n * sizeof(struct b));
    if (p == 0) {
        return 0;
    }
    g(p + i);
    last(p + i);
    p[i].z[2] = 5;
    free(p);
    return 0;
}

int tail(void) {
    struct b *n = malloc(16);
    if (n == 0) {
        return 0;
    }
    n->z[2] = 5;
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

int32 last(struct b* n) {
    requires defined(&n->w);
    ensures result == 0;
}

int32 exact() {
    ensures result == 0;
}

int32 counted(int32 n, int32 i) {
    requires 1 <= n and n <= 1000;
    requires 0 <= i and i < n;
    ensures result == 0;
}

int32 tail() {
    ensures result == 0;
}
```

```expect
pass
```
