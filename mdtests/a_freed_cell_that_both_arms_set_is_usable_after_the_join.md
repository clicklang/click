# A freed cell that both arms set is usable after the join

No arm leaves the freed pointer in `*a`.

```c filename=t.c
#include <stdlib.h>
void drop_at(int **x);
void reset(int **x);
int f(int **a, int c) {
    drop_at(a);
    if (c) {
        *a = 0;
    } else {
        reset(a);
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

extern void reset(int32** x) {
    owns *x;
    ensures *x == 0;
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
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
