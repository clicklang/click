# An allocation lent through a returned pointer is unwritten under a stored one

The allocated twin of
`a_local_lent_through_a_returned_pointer_is_unwritten_under_a_stored_one.md`.

```c filename=same.c
#include <stdlib.h>
void nop(int *d) { }
int *same(int *q) { return q; }
int f(void) {
    int *h[1];
    int r = 0;
    int *p = malloc(2 * sizeof(int));
    if (p == 0) return 0;
    h[0] = p;
    int *q = same(p);
    nop(q);
    r = h[0][1];
    free(p);
    return r;
}
```

```click
verifying "same.c";
void nop(int32* d) { owns uninitialized(d[0..2]); }
int32* same(int32* q) { ensures result == q; }
int32 f() { ensures result == result; }
```

```expect
fail: read of uninitialized storage
```
