# A pointer is compared after a loop copies an older global pointer

The loop copies the pointer in `last`, a global. That pointer is older than the new
block at `m`, and a pointer is not a part of another one, so `a[2]` still holds an
older pointer.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int *last;
int f(int *r, int **a) {
    int *m = make();
    int i = 0;
    int same;
    last = r;
    while (i < 2) {
        a[1] = last;
        i = i + 1;
    }
    same = a[2] == r;
    free(m);
    return same;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* r, int32** a) {
    owns a[0..4];
    owns last;
    views r[0..1];
    requires a[2] == r;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        invariant a[2] == r;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
