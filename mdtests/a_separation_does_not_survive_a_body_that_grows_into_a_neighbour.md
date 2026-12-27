# A separation does not survive a body that grows into a neighbour

`f` folds `top(p, d)` over `d[0..1]` and holds the next cell, `d[1..2]`,
beside it. Inside the scope it sets the length to 2, so the closing takes that
neighbour in. What the opening exposed is not joined with memory held beside
it: the body did not get its own pieces back, and `top` now covers `d[1..2]`.

```c filename=grow.c
struct vec { int n; int tag; };
void f(struct vec *p, int *d) { p->n = 1; p->n = 2; }
```

```click
import click::separation;
verifying "grow.c";
resource top(p: struct vec*, d: int32*) { owns *p; owns d[0..p->n]; }

void f(struct vec* p, int32* d) {
    consumes *p;
    consumes d[0..2];
    produces top(p, d);
    ensures separate(top(p, d), memory(d[1..2]));
} by {
    step();
    fold(top(p, d));
    have separate(top(p, d), memory(d[1..2])) by close();
    with (top(p, d)) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(top(p, d), memory(d[1..2]))` failed
```
