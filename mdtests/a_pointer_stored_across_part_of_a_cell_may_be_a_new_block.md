# a pointer stored across part of a cell may be a new block

The new block's address is stored four bytes into `a[1]`, so it may have left
part of a freed block's pointer there. The store begins at another address than
`a[1]`, but its bytes overlap the cell.

```c filename=a_pointer_stored_across_part_of_a_cell_may_be_a_new_block.c
#include <stdlib.h>

int stored(int **a, int *q) {
    int *m = malloc(sizeof(int));
    if (!m) {
        return 0;
    }
    a[1] = 0;
    *(int **)(void *)((char *)(void *)a + 12) = m;
    free(m);
    return a[1] == q;
}
```

```click
verifying "a_pointer_stored_across_part_of_a_cell_may_be_a_new_block.c";

int32 stored(int32 **a, int32 *q) {
    owns a[0..3];
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
