# A loop that frees one element leaves another usable

Each pass leaves `a[k]` pointing into a freed block. `a[j]` is another element,
because `j != k`, so it may be read in the loop and after it.

```c filename=t.c
#include <stdlib.h>
int *make(void);
int f(int **a, int j, int k) {
    int empty = 0;
    int i = 0;
    while (i < 3) {
        empty = a[j] == 0;
        int *m = make();
        a[k] = m;
        free(m);
        i = i + 1;
    }
    return empty + (a[j] == 0);
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32** a, int32 j, int32 k) {
    requires 0 <= j and j < 4;
    requires 0 <= k and k < 4;
    requires j != k;
    owns a[0..4];
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        invariant 0 <= empty and empty <= 1;
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
