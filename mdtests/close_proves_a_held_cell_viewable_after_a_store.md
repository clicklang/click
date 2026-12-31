# A held cell is viewable after memory changes

The function still owns `p[0..1]` after the store and the allocation, so the
cell is viewable at each later point. The held range is the goal itself, with
nothing to narrow.

```c filename=t.c
#include <stdlib.h>
int f(int *p, const int *r) {
    *p = 1;
    int *q = malloc(4);
    if (q == 0) { return 0; }
    free(q);
    return 1;
}
```

```click
verifying "t.c";
int32 f(int32* p, const int32* r) {
    owns p[0..1];
    views r[0..1];
    ensures 0 == 0;
} by {
    step();
    have viewable(p[0..1]) by { close(); }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    have viewable(p[0..1]) and viewable(r[0..1]) by { close(); }
    have p == 0 or viewable(p[0..1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
