# A pointer read from a member array of a folded box is freed through it

The cell is an element of an array inside the struct. The call keeps it, so
`x` points to the freed block.

```c filename=t.c
#include <stdlib.h>
struct inner { int k; int *p; };
struct outer { int n; struct inner in; int *w[4]; };
void tick(void);
int member(struct outer *a) {
    int *x = a->w[1];
    tick();
    free(a->w[1]);
    return x == 0;
}
```

```click
verifying "t.c";

abstract resource token();

resource in_array(a: struct outer*) {
    owns a->w[0..4];
    owns a->w[1][0..1];
    owns allocation(a->w[1], 4);
}

extern void tick() {
    owns token();
}

int32 member(struct outer* a) {
    owns token();
    consumes in_array(a);
    ensures 0 == 0;
} by {
    unfold(in_array(a));
    step();
    step();
    fold(in_array(a));
    step();
    unfold(in_array(a));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
