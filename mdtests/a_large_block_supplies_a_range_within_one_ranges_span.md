# A large block supplies a range that fits

The block is longer than any range with `int32` bounds, and lends 1,000 of its
cells.

```c filename=block.c
#include <stdlib.h>
int rd(int *b, int n) { return n; }
int f(void) {
    int *q = malloc(8000000000ul);
    if (q == 0) { return 0; }
    int r = rd(q, 1000);
    free(q);
    return r == 2000000000;
}
```

```click
verifying "block.c";
int32 rd(int32* b, int32 n) {
    owns uninitialized(b[0..n]);
    ensures result <= 1073741823;
}
int32 f() { ensures result == 0; }
```

```expect
pass
```
