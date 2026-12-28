# A new block's end is not compared with a stale pointer

`q` may point past the end of the freed `*p`, and so may equal the end of the
new block. The comparison is refused as one with the block's start is.

```c filename=t.c
#include <stdlib.h>
int f(int *p, int *q) {
    free(p);
    int *n = malloc(4);
    if (n == 0) return 0;
    int r = q == n + 1;
    free(n);
    return r;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
