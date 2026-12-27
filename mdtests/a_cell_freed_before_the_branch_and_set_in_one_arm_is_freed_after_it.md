# A cell freed before the branch and set in one arm is freed after it

The first arm leaves the freed pointer in `*a`.

```c filename=t.c
#include <stdlib.h>
void drop_at(int **x);
int f(int **a, int c) {
    drop_at(a);
    if (c) {
    } else {
        *a = 0;
    }
    return *a == 0;
}
```

```click
verifying "t.c";

extern void drop_at(int32** x) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..2];
    consumes allocation(*x, 8);
    ensures *x == old(*x);
}

int32 f(int32** a, int32 c) {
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
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
