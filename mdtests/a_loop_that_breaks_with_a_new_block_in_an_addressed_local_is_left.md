# A loop that breaks with a new block in an addressed local is left

`x` holds the new block at the `break` and null at the other exit. Its address
is taken after the loop, so it is kept in memory. The two exits still have a
common state.

```c filename=t.c
#include <stdlib.h>
int *make(void);
void peek(int **p);
int f(int k) {
    int *m = make();
    int *x = 0;
    int j = 0;
    while (j < 2) {
        if (j == k) {
            x = m;
            break;
        }
        j = j + 1;
    }
    peek(&x);
    free(m);
    return j;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

extern void peek(int32** p) {
    views p[0..1];
}

int32 f(int32 k) {
    ensures result <= 2;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= j and j <= 2;
        decreases 2 - j;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
