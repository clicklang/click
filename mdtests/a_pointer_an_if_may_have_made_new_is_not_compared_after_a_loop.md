# A pointer an `if` may have made new is not compared after a loop

After the `if`, `z` may be the new block, and so may `a[0]`. The loop stores only
null, which does not show otherwise.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int **a, int *r, int c) {
    int *m = make();
    int *z = r;
    if (c) {
        z = m;
    }
    a[0] = z;
    a[1] = m;
    int i = 0;
    while (i < 1) {
        a[1] = 0;
        i = i + 1;
    }
    int same = a[0] == r;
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

int32 f(int32** a, int32* r, int32 c) {
    owns a[0..2];
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => { }
    }
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
