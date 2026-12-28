# A new block is not compared with an unknown pointer before its null test

The result may be a block, so the refusal does not wait for the test.

```c filename=t.c
#include <stdlib.h>
int f(int *q) {
    int *n = malloc(4);
    int r = q == n;
    if (n != 0) {
        free(n);
    }
    return r;
}
```

```click
verifying "t.c";

int32 f(int32* q) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
