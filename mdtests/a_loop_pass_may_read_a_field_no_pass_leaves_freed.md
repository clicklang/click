# A loop pass may read a field no pass leaves freed

Each pass leaves `b->p` in a freed block and reads only `b->q`.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int f(struct box *b) {
    int r = 0;
    int i = 0;
    while (i < 2) {
        r = b->q == 0;
        int *m = malloc(4);
        if (m != 0) {
            b->p = m;
            free(m);
        }
        i = i + 1;
    }
    b->p = 0;
    return r;
}
```

```click
verifying "t.c";

int32 f(struct box* b) {
    owns *b;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant r == 0 or r == 1;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
pass
```
