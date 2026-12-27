# A local both arms of a loop body free is not usable in the next pass

The join is inside the loop, so the end of the pass depends on what the join kept.

```c filename=t.c
#include <stdlib.h>
int *get(void);
void drop_at(int **x);
int f(int c) {
    int *d = 0;
    int i = 0;
    int u = 0;
    while (i < 2) {
        if (i == 1) {
            u = d == 0;
        }
        d = get();
        if (c) {
            drop_at(&d);
        } else {
            drop_at(&d);
        }
        i = i + 1;
    }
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

int32 f(int32 c) {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
        maintain by {
            branch {
                true => { step(); }
                false => { }
            }
            step();
            step();
            branch {
                true => { step(); }
                false => { step(); }
            }
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the next pass of the loop may read the local `d`
```
