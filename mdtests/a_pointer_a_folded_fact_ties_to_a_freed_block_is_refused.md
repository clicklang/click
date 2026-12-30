# A pointer a folded fact ties to a freed block is refused

`body(q)` stays folded, and its own fact says that `q->next` is `b.t`, the block
at `p`. The free leaves the cell as it was, so it still holds the freed pointer.

```c filename=t.c
#include <stdlib.h>
struct s { struct s *next; long v; };
int f(struct s *p, struct s *q) {
    free(p);
    return q->next == 0;
}
```

```click
verifying "t.c";

resource body(q: struct s*) {
    field t: struct s*;
    owns q->next;
    fact q->next == t;
}

int32 f(struct s* p, struct s* q) {
    consumes allocation(p, 16);
    consumes *p;
    owns b: body(q);
    requires b.t == p;
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
