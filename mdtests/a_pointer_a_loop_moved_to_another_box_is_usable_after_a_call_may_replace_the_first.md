# A pointer a loop moved to another box is usable after a call may replace the first

The loop runs once and swaps the blocks of two boxes. The invariant says that `x`
is in the second box then. That box is open at the call and not given to it, so
`x` points to memory the function still owns.

```c filename=t.c
#include <stdlib.h>
void renew(int **b);
int f(int **b, int **d, int *w, int n) {
    int *x = b[0];
    int i = 0;
    while (i < n) {
        int *t = b[0];
        b[0] = d[0];
        d[0] = t;
        i = i + 1;
    }
    renew(b);
    int r = x == w;
    free(d[0]);
    return r;
}
```

```click
verifying "t.c";

resource boxed(b: int32**) {
    field q: int32*;
    owns b[0..1];
    owns b[0][0..1];
    owns allocation(b[0], 4);
    fact b[0] == q;
}

extern void renew(int32** b) { owns h: boxed(b); }

int32 f(int32** b, int32** d, int32* w, int32 n) {
    owns h: boxed(b);
    consumes k: boxed(d);
    produces d[0..1];
    owns w[0..1];
    requires n == 1;
    ensures 0 == 0;
} by {
    unfold(h);
    step();
    step();
    let h = fold(boxed(b), { q: b[0] });
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        owns h: boxed(b);
        owns k: boxed(d);
        invariant 0 <= i and i <= n;
        invariant i == 0 implies h.q == x;
        invariant i == 1 implies k.q == x;
        initialize by close();
        maintain by {
            unfold(h);
            unfold(k);
            step();
            step();
            step();
            step();
            let h = fold(boxed(b), { q: b[0] });
            let k = fold(boxed(d), { q: d[0] });
            step();
            close();
        }
    }
    have i == 1 by close();
    unfold(k);
    step(renew, { h: h });
    step();
    have x == d[0] by { close(); }
    have viewable(d[0][0..1]) by { observe(d[0][0..1]); }
    have viewable(x[0..1]) by { rewrite(x, d[0]); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
