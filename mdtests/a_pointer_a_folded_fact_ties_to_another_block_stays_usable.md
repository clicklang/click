# A pointer a folded fact ties to another block stays usable

The folded resource says that `q->next` is the block at `r`, which the function
still owns, so the free of `p` does not end it.

```c filename=t.c
#include <stdlib.h>
struct s { struct s *next; long v; };
int f(struct s *p, struct s *q, struct s *r) {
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

int32 f(struct s* p, struct s* q, struct s* r) {
    consumes allocation(p, 16);
    consumes *p;
    owns allocation(r, 16);
    owns *r;
    owns b: body(q);
    requires b.t == r;
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
