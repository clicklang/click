# A loop may replace the blocks of two pointers

The first call frees a block while `b` holds what the pass before left in it. The
loop holds the block of `b` by name, so a free of it would be seen.

```c filename=t.c
#include <stdlib.h>
int *renew(int *x);
int f(int *a, int *b, int k) {
    int i = 0;
    while (i < k) {
        a = renew(a);
        b = renew(b);
        i = i + 1;
    }
    free(a);
    free(b);
    return 0;
}
```

```click
verifying "t.c";

spec enum Unit { One }

resource block(p: int32*) {
    field unit: Unit;
    owns *p;
    owns allocation(p, 4);
    fact p != 0;
}

extern int32* renew(int32* x) {
    consumes before: block(x);
    produces after: block(result);
}

int32 f(int32* a, int32* b, int32 k) {
    consumes first: block(a);
    consumes second: block(b);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns first: block(a);
        owns second: block(b);
        maintain by {
            let { after: first } = step(renew, { before: first });
            step();
            let { after: second } = step(renew, { before: second });
            step();
            step_until(loop(0).back_edge);
            close();
        }
    }
    let {} = unfold(first);
    let {} = unfold(second);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
