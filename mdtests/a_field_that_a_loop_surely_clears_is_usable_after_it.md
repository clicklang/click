# A field that a loop surely clears is usable after it

`s->p` points into a freed block where the loop starts, and the loop clears it.
A loop may run no pass, so the proof says that this one ran: `0 < i` after it
gives `s->p == 0`, and a null pointer is not one into the freed block.

```c filename=t.c
#include <stdlib.h>
struct holder { int *p; };
int *make(void);
int f(struct holder *s) {
    int *m = make();
    s->p = m;
    free(m);
    int i = 0;
    while (i < 2) {
        s->p = 0;
        i = i + 1;
    }
    return s->p == 0;
}
```

```click
verifying "t.c";

extern int32* make() {
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(struct holder* s) {
    owns *s;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        invariant 0 < i implies s->p == 0;
        decreases 2 - i;
    }
    have 0 < i by close();
    have s->p == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
