# An allocation may be assigned inside a condition

`if (!(t = malloc(n)))` tests the pointer it stores, so each arm knows whether
the block exists.

```c filename=condition.c
#include <stdlib.h>
int f(void) {
    char *t;
    if (!(t = (char *)malloc(16))) return 0;
    t[0] = 7;
    int r = t[0];
    free(t);
    return r - 7;
}
int g(void) {
    int *t;
    if ((t = calloc(4, sizeof(int))) == NULL) return 0;
    int r = t[2];
    free(t);
    return r;
}
```

```click
verifying "condition.c";

int32 f() {
    ensures result == 0;
}

int32 g() {
    ensures result == 0;
}
```

```expect
pass
```
