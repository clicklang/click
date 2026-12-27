# A new block a loop stored is not compared with a pointer that may be stale

The loop stores `m`, made before it, in `a`. `a_loop_that_stores_no_pointer_hides_no_new_block.md`
is the control.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *b, int *q) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int i = 0;
    while (i < 2) {
        a[i] = m;
        i = i + 1;
    }
    int r = a[0] == q;
    free(m);
    return r;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32* b, int32* q) {
    owns a[0..2];
    owns b[0..2];
    ensures 0 == 0;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
