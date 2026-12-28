# A stored new block read at an unknown index is not compared with a pointer that may be stale

`a[k]` is the new block when `k` is 0.
`an_element_apart_from_a_stored_new_block_is_compared_with_any_pointer.md` is the
control.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int *z = a[0];
    a[0] = m;
    int d = a[k] == q;
    a[0] = z;
    free(m);
    return d;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32* q, int32 k) {
    owns a[0..4];
    requires 0 <= k and k < 4;
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
