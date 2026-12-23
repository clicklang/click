# A block does not supply more cells than one `int32` range may hold

The block really has room for 2,000,000,000 `int32` cells, but a range with
`int32` bounds may hold 1,073,741,823, and `rd` reads that limit from the
range it owns. Without the check, `f` returned 1 while Click proved 0.

```c filename=block.c
#include <stdlib.h>
int rd(int *b, int n) { return n; }
int f(void) {
    int *q = malloc(8000000000ul);
    if (q == 0) { return 0; }
    int r = rd(q, 2000000000);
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
fail: missing resource fact
```
