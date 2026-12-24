# An allocated result's pointer cell is read after the call that made it

`cell` returns a new block holding the address of `x`, so the store through
`*o` changes `x`, and `f` returns 5. The block did not exist before the call,
so a read of its cell cannot be named in an earlier state.

```c filename=allocated_pointer_cell.c
#include <stdlib.h>

int **cell(int *s);
void drop(int **o) { free(o); }

int f(void) {
    int x = 1;
    int **o = cell(&x);
    **o = 5;
    drop(o);
    return x;
}
```

```click
verifying "allocated_pointer_cell.c";

extern int32** cell(int32* s) {
    allocates(result, 8);
    produces result[0..1];
    ensures result != 0;
    ensures *result == s;
}

void drop(int32** o) {
    consumes allocation(o, 8);
    consumes o[0..1];
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 5, right side evaluated to 1
```
