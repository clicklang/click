# A loop's freed element is not usable at another spelling of its index

Each pass leaves `a[k + 2]` pointing into a freed block. `a[k + 1 + 1]` is the
same element.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int **a, int k) {
    int i = 0;
    while (i < 3) {
        int *m = make();
        a[k + 2] = m;
        free(m);
        i = i + 1;
    }
    return a[k + 1 + 1] == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32** a, int32 k) {
    requires 0 <= k and k < 4;
    owns a[0..6];
    ensures 0 <= result;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
