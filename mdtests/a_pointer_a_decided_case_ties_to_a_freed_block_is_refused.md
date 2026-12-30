# A pointer a decided case ties to a freed block is refused

`requires b.k == K::A` decides the case of the folded `body(q)`, whose fact says
that `q->next` is `b.t`, the freed block at `p`.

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

spec enum K { A, B }

resource body(q: struct s*) {
    field k: K;
    field t: struct s*;
    match k {
        K::A => {
            owns q->next;
            fact q->next == t;
        },
        K::B => {
            owns q->next;
        },
    }
}

int32 f(struct s* p, struct s* q) {
    consumes allocation(p, 16);
    consumes *p;
    owns b: body(q);
    requires b.k == K::A;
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
