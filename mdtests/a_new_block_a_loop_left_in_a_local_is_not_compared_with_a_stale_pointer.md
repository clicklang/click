# A new block a loop left in a local is not compared with a stale pointer

The second pass gives `x` the new block that the first gave `y`. After the loop
`x` is known only as some pointer, which may be to that block.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
};
int *make(void);
int f(int *r) {
    int *m = make();
    int *x = r;
    int *y = r;
    int i = 0;
    while (i < 2) {
        x = y;
        y = m;
        i = i + 1;
    }
    int same = x == r;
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

int32 f(int32* r) {
    ensures 0 == 0;
} by {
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
