# A block a call may have freed is not separate from a new one

`may` can have freed `*p`, and `malloc` can then return the same address. That
`*p` could be read before the call does not show it alive after.

```c filename=t.c
#include <stdlib.h>
extern void may(int *p);
int f(int *p) {
    may(p);
    int *q = malloc(4);
    if (q == 0) { return 0; }
    free(q);
    return 0;
}
```

```click
verifying "t.c";
spec enum Fate { Kept, Freed }
resource left(p: int32*) {
    field fate: Fate;
    match fate {
        Fate::Kept => { owns p[0..1]; owns allocation(p, 4); },
        Fate::Freed => { },
    }
}
extern void may(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces h: left(p);
}
int32 f(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces h: left(p);
    ensures result == 0;
} by {
    step();
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    have separate(memory(q[0..1]), memory(p[0..1])) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(memory(q[0..1]), memory(p[0..1]))`
```
