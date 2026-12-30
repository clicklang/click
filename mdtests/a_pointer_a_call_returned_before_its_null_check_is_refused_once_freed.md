# A pointer a call returned before its null check is refused once freed

`id` returns its argument, so `k` points to the block that `free(t)` ends. No
memory cell holds it.

```c filename=t.c
#include <stdlib.h>
int *id(int *q);
int f(void) {
    int *t = malloc(4);
    int *k = id(t);
    if (!t) return 9;
    free(t);
    return k == 0;
}
```

```click
verifying "t.c";
extern int32* id(int32* q) { ensures result == q; }
int32 f() {
    ensures 0 <= result;
}
```

```expect
fail: use of a pointer into a freed allocation
```
