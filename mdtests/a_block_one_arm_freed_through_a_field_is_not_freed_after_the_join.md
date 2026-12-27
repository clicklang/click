# A block one arm freed through a field is not freed after the join

Both releases name the block through `b->p`.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int *get(void);
int f(struct box *b, int error) {
    int *m;
    int u;
    m = get();
    b->p = m;
    if (error != 0) {
        free(b->p);
        u = 1;
    } else {
        u = 0;
    }
    if (error == 0) {
        free(b->p);
    }
    return u;
}
```

```click
resource kept(p: int32*, error: int32) {
    if error == 0 {
        owns allocation(p, 4);
        owns p[0..1];
    }
}

verifying "t.c";

extern int32* get() {
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}

int32 f(struct box* b, int32 error) {
    owns b->p;
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    branch ensuring {
        owns kept(m, error);
    } {
        true => { step(); step(); fold(kept(m, error)); }
        false => { step(); fold(kept(m, error)); }
    }
    branch {
        true => { unfold(kept(m, error)); step(); }
        false => { unfold(kept(m, error)); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot free an allocation whose lifetime has already ended
```
