# A pointer read from a nested field of a folded box is freed through it

The cell is a field of a struct inside the one the resource is about. The call keeps it, so
`x` points to the freed block.

```c filename=t.c
#include <stdlib.h>
struct inner { int k; int *p; };
struct outer { int n; struct inner in; int *w[4]; };
void tick(void);
int nested(struct outer *a) {
    int *x = a->in.p;
    tick();
    free(a->in.p);
    return x == 0;
}
```

```click
verifying "t.c";

abstract resource token();

resource in_struct(a: struct outer*) {
    owns a->in.p;
    owns a->in.p[0..1];
    owns allocation(a->in.p, 4);
}

extern void tick() {
    owns token();
}

int32 nested(struct outer* a) {
    owns token();
    consumes in_struct(a);
    ensures 0 == 0;
} by {
    unfold(in_struct(a));
    step();
    step();
    fold(in_struct(a));
    step();
    unfold(in_struct(a));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
