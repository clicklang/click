# Cells beside the elements a loop left freed stay usable

The loop leaves only `a[0]` and `a[1]` in freed blocks: `i` is below 2 where
it writes. `b->p` is another object, though both addresses are arguments.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b, int **a) {
    int i = 0;
    while (i < 2) {
        int *m = malloc(4);
        if (m != 0) {
            a[i] = m;
            free(m);
        }
        i = i + 1;
    }
    return a[3] == b->p;
}
```

```click
verifying "t.c";

int32 f(struct box* b, int32** a) {
    owns *b;
    owns a[0..4];
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
pass
```
