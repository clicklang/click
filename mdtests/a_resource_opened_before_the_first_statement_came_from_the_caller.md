# A resource opened before the first statement came from the caller

`f` puts a new block in `c` and ends both boxes. The proof opens `bx(b)` before
any statement runs, so what it hides was there before the new block.

```c filename=t.c
#include <stdlib.h>
struct box { int *p; };
int *mk(void);
void end(struct box *b);
int f(struct box *b, struct box *c) {
    int *t = mk();
    free(c->p);
    c->p = t;
    end(b);
    end(c);
    return 0;
}
```

```click
verifying "t.c";

resource cell(x: int32*) { owns x[0..1]; owns allocation(x, 4); fact x != 0; }
resource bx(b: struct box*) { let q: int32* where b->p == q; owns b->p; owns cell(q); }

extern int32* mk() { produces cell(result); }
extern void end(struct box* b) { consumes bx(b); produces b->p; }

int32 f(struct box* b, struct box* c) {
    consumes bx(b);
    consumes bx(c);
    produces b->p;
    produces c->p;
    ensures result == 0;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    unfold(bx(c));
    unfold(cell(c->p));
    step();
    step();
    step();
    fold(bx(c));
    unfold(bx(c));
    fold(bx(c));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
