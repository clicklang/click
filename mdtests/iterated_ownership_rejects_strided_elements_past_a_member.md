# Strided elements stay inside the member their pointer designates

`p->a` designates four cells. The clause has two indices, which fit, but its
elements are four cells each, so it owns `d[0..8]` and reaches into `p->b`. A
callee given the clause could write `d[5]` through a pointer to `a`, which C
leaves undefined.

```c filename=members.c
struct s { int a[4]; int b[4]; };
int g(int* d, int* occ) { d[5] = 7; return d[5]; }
int f(struct s* p, int* occ) {
    int z = 0;
    return g(p->a, occ);
}
```

```click
resource cells(d: int32*, occ: int32*) {
    owns occ[0..2];
    forall (k: int32) where 0 <= k and k < 2 {
        if occ[k] == 0 {
            owns d[4 * k..4 * k + 4];
        }
    }
}

verifying "members.c";

int32 g(int32* d, int32* occ) {
    consumes cells(d, occ);
    requires forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 0 };
    ensures result == 7;
} by {
    unfold(cells(d, occ));
    unfold(cells(d, occ)[..]);
    step();
    step();
    close();
}

int32 f(struct s* p, int32* occ) {
    consumes *p;
    consumes occ[0..2];
    requires forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 0 };
    ensures result == 7;
} by {
    step();
    fold(cells(p->a, occ)[..]);
    fold(cells(p->a, occ));
    step();
    step();
    step();
    close();
}
```

```expect
fail: reaches outside the 16-byte subobject its pointer designates
```
