# A store through an allocated result's pointer cell is read back

The true claim for
[the refused one](an_allocated_results_pointer_cell_is_read_after_the_call.md):
the store through `*o` writes `x`.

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
    ensures result == 5;
}
```

```expect
pass
```
