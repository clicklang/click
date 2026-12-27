# A freed cell kept by an arm of an earlier branch is freed

Both conditions may hold, and then `*a` still holds the freed pointer.

```c filename=t.c
#include <stdlib.h>
int f(int **a, int c, int e) {
    free(*a);
    if (c) {
    } else {
        *a = 0;
    }
    if (e) {
    } else {
        *a = 0;
    }
    return *a == 0;
}
```

```click
verifying "t.c";

int32 f(int32** a, int32 c, int32 e) {
    owns *a;
    requires *a != 0;
    consumes (*a)[0..2];
    consumes allocation(*a, 8);
    ensures true;
} by {
    step();
    branch {
        true => { }
        false => { step(); }
    }
    branch {
        true => { }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
