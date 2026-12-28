# A loop that frees one element of two leaves the other usable

Each pass leaves `a[k]` pointing into a freed block. In each case of the split,
`k` has one value, so `a[1 - k]` is known to be the other element.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int **a, int k) {
    int i = 0;
    while (i < 3) {
        int *m = make();
        a[k] = m;
        free(m);
        i = i + 1;
    }
    return a[1 - k] == 0;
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
    requires 0 <= k and k < 2;
    owns a[0..2];
    ensures result == 0 or result == 1;
} by {
    if k == 0 {
        step_until(loop(0).entry);
        loop {
            invariant 0 <= i and i <= 3;
            decreases 3 - i;
        }
        step_until(function.exit);
        close();
    } else {
        have k == 1 by close();
        step_until(loop(0).entry);
        loop {
            invariant 0 <= i and i <= 3;
            decreases 3 - i;
        }
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
