# A local a call frees through its address is not usable after a break

Both exits leave `d` pointing into a freed block, and each by a fact of its own.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop_at(int **x);
int f(void) {
    int *d = 0;
    int i = 0;
    int u = 0;
    while (1) {
        d = get();
        if (i == 1) {
            drop_at(&d);
            break;
        }
        drop_at(&d);
        i = i + 1;
        if (i >= 2) {
            break;
        }
    }
    u = d == 0;
    return u;
}
```

```click
verifying "t.c";

extern int32* get() {
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop_at(int32** x) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..1];
    consumes allocation(*x, 4);
    ensures *x == old(*x);
}

int32 f() {
    ensures true;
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
fail: use of a pointer into a freed allocation
```
