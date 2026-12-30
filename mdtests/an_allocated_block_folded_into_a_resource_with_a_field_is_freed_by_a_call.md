# An allocated block folded into a resource with a field is freed by a call

The right to free the block moves to `drop` inside the instance.

```c filename=t.c
#include <stdlib.h>

void drop(int *x);

int f(void) {
    int *p = malloc(4);
    if (p == 0) return 0;
    p[0] = 1;
    drop(p);
    return 0;
}
```

```click
verifying "t.c";

resource blk(p: int32*) {
    field v: Integer;
    owns p[0..1];
    owns allocation(p, 4);
    fact p != 0;
}

extern void drop(int32* x) {
    consumes h: blk(x);
}

int32 f() {
    ensures result == 0;
} by {
    step();
    step();
    if (p != 0) {
        step();
        step();
        step();
        let h = fold(blk(p), { v: 1 });
        step(drop, { h: h });
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
