# A pointer read from an element of a folded box keeps its value

`tick` keeps the folded box, so `free(a[1])` frees the block that `x` points to. `x` is still not null.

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
    fact a[1] != 0;
}

extern void tick() {
    owns token();
}

int32 element(int32** a) {
    owns token();
    consumes slot(a);
    ensures result == 0;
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
pass
```
