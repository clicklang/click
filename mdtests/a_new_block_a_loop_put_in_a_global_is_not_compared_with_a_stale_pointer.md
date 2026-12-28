# A new block a loop put in a global is not compared with a stale pointer

The loop assigns the new block's pointer to the global `h`, which is memory as
`*p` is. Nothing shows that `r` points to a live object.

```c filename=t.c
#include <stdlib.h>
struct box {
    int *p;
    int *q;
    int n;
};
int *make(void);
int *h;
int f(int *r) {
    int *m = make();
    h = r;
    int i = 0;
    while (i < 1) {
        h = m;
        i = i + 1;
    }
    i = h == r;
    free(m);
    return i;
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
    owns h;
    ensures 0 == 0;
} by {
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
