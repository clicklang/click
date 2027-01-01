# An array's pointer is compared after a loop that stores integers

The loop stores only in `b`. The invariant says that `a[0]` is still `q`, which the view
shows live.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int *b, int *q) {
    int *m = malloc(4);
    if (m == 0) {
        return 0;
    }
    int i = 0;
    while (i < 2) {
        b[i] = 1;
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
    views q[0..1];
    requires a[0] == q;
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
        invariant a[0] == q;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
