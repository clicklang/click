# A member whose body is open cannot be folded into another resource

`unfold(slot(pool, p))` exposes the cell and leaves the folded member in the
context, to be restored there. Folding it into `wrap` and lending that would
give `poke` the cell a second time. `f` would still know `p[0] == 7`, and
`life` would be proved to return 7. Compiled and run, it returns 9.

```c filename=an_open_member_cannot_be_folded_into_another_resource.c
void poke(int* pool, int* q) { q[0] = 9; }
int f(int* pool, int* p) {
    p[0] = 7;
    poke(pool, p);
    return p[0];
}
int life(void) {
    int pool;
    int x;
    int r;
    pool = 0;
    x = 0;
    r = f(&pool, &x);
    return r;
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
resource wrap(pool: int32*, p: int32*) { owns slot(pool, p); }
verifying "an_open_member_cannot_be_folded_into_another_resource.c";
void poke(int32* pool, int32* q) {
    owns wrap(pool, q);
} by { unfold(wrap(pool, q)); unfold(slot(pool, q)); step(); fold(slot(pool, q)); fold(wrap(pool, q)); step_until(function.exit); close(); }
int32 f(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures result == 7;
} by {
    unfold(slot(pool, p));
    step();
    fold(wrap(pool, p));
    step();
    unfold(wrap(pool, p));
    have p[0] == 7;
    step();
    fold(slot(pool, p));
    close();
}
int32 life() { ensures result == 7; } by {
    step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &x));
    step();
    destroy(slot(&pool, &x));
    destroy(authority(slot(&pool, _)));
    step_until(function.exit);
    close();
}
```

```expect
fail: population body is open
```
