# A pointer one arm took is used where a second flag rules that arm out

After the arms join, `z` is `p` or `q`. It is `p` only if `c` was not zero, and
exactly one of the two flags is zero, so where `d` is not zero `z` is `q`. With
one `requires` for each way the flags cannot stand, the second `if` is enough. If one
`requires` lists the two cases instead, the proof states `c == 0` before the use.

```c filename=t.c
#include <stdlib.h>
int clauses(int *p, int *q, int c, int d) {
    int u = 0;
    int *z = q;
    if (c) {
        z = p;
    }
    free(p);
    if (d) {
        u = z == 0;
    }
    free(q);
    return u;
}

int cases(int *p, int *q, int c, int d) {
    int u = 0;
    int *z = q;
    if (c) {
        z = p;
    }
    free(p);
    if (d) {
        u = z == 0;
    }
    free(q);
    return u;
}
```

```click
verifying "t.c";

int32 clauses(int32* p, int32* q, int32 c, int32 d) {
    requires c == 0 or d == 0;
    requires c != 0 or d != 0;
    consumes *p;
    consumes allocation(p, 4);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}

int32 cases(int32* p, int32* q, int32 c, int32 d) {
    requires (c == 0 and d != 0) or (c != 0 and d == 0);
    consumes *p;
    consumes allocation(p, 4);
    consumes *q;
    consumes allocation(q, 4);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step();
    branch {
        true => { 
            have c == 0;
            step();
         }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
