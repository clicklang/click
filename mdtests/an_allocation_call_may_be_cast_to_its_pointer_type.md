# An allocation call may be cast to its pointer type

`(struct item *)calloc(...)` allocates the same block as the call without the
cast. The cast names the type of the storage, in a declaration as in an
assignment.

```c filename=cast.c
#include <stdlib.h>
struct item { int a; int b; };
int zeroed(void) {
    struct item *p = (struct item *)calloc(1, sizeof(struct item));
    if (!p) return 0;
    int r = p->a;
    free(p);
    return r;
}
int stored(void) {
    int *p;
    p = (int *)malloc(2 * sizeof(int));
    if (!p) return 3;
    p[1] = 3;
    int r = p[1];
    free(p);
    return r;
}
```

```click
verifying "cast.c";

int32 zeroed() {
    ensures result == 0;
}

int32 stored() {
    ensures result == 3;
}
```

```expect
pass
```
