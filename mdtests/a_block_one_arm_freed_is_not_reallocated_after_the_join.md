# A block one arm freed is not reallocated after the join

After the join the block is recorded as live, from one arm, and as freed, from the other.
The release is refused, as it is when `p` is a parameter.

```c filename=t.c
#include <stdlib.h>
int *get(void);
int f(int error) {
    int *p;
    int u;
    p = get();
    if (error != 0) {
        free(p);
        u = 1;
    } else {
        u = 0;
    }
    if (error == 0) {
        int *q;
        q = realloc(p, 8);
        if (q) {
            free(q);
        } else {
            free(p);
        }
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

int32 f(int32 error) {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    branch ensuring {
        owns kept(p, error);
    } {
        true => { step(); step(); fold(kept(p, error)); }
        false => { step(); fold(kept(p, error)); }
    }
    if error == 0 {
        step();
        unfold(kept(p, error));
        step();
        step();
        step();
        if q != 0 {
            step_until(function.exit);
            close();
        } else {
            step_until(function.exit);
            close();
        }
    } else {
        step();
        unfold(kept(p, error));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: cannot free an allocation whose lifetime has already ended
```
