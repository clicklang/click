# A pointer read from one element of a folded box is freed through it

`owns a[1];` owns the cell that `owns a[1..2];` does. The call keeps it, so
`x` points to the freed block.

```c filename=t.c
#include <stdlib.h>
void tick(void);
int element(int **a) {
    int *x = a[1];
    tick();
    free(a[1]);
    return x == 0;
}
```

```click
verifying "t.c";

abstract resource token();

resource slot(a: int32**) {
    owns a[1];
    owns a[1][0..1];
    owns allocation(a[1], 4);
}

extern void tick() {
    owns token();
}

int32 element(int32** a) {
    owns token();
    consumes slot(a);
    ensures 0 == 0;
} by {
    unfold(slot(a));
    step();
    step();
    fold(slot(a));
    step();
    unfold(slot(a));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
