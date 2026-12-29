# A call frees a block it was given field by field

The two fields of `q` are its whole block, so the cell the caller keeps is not
in it.

```c filename=t.c
#include <stdlib.h>
struct pair { int a; int b; };
void drop(struct pair *x) { free(x); }
int f(struct pair *p, struct pair *q) {
    drop(q);
    return p->a;
}
```

```click
verifying "t.c";
resource pair_at(p: struct pair*) {
    field v: int32;
    owns allocation(p, sizeof(struct pair));
    owns p->a;
    owns p->b;
    fact p->a == v;
}
resource cell(p: struct pair*) {
    field v: int32;
    owns p->a;
    fact p->a == v;
}
void drop(struct pair* x) {
    consumes gone: pair_at(x);
} by {
    unfold(gone);
    step_until(function.exit);
    close();
}
int32 f(struct pair* p, struct pair* q) {
    owns kept: cell(p);
    consumes gone: pair_at(q);
    ensures 0 == 0;
} by {
    step(drop, { gone: gone });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
