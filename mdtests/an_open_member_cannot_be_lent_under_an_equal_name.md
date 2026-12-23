# A member whose body is open cannot be lent under an equal name

`p == q`, so `slot(pool, q)` is the member whose body `f` has open. Lending it
would let `poke` write the cell while `f` still knows `p[0] == 7`. `life` would
be proved to return 7. Compiled and run, it returns 9. Closing the member first
is accepted: `mdtests/a_closed_member_may_be_lent_under_an_equal_name.md`.

```c filename=an_open_member_cannot_be_lent_under_an_equal_name.c
void poke(int* pool, int* q) { q[0] = 9; }
int f(int* pool, int* p, int* q) {
    p[0] = 7;
    poke(pool, q);
    return p[0];
}
int life(void) {
    int pool;
    int x;
    int r;
    pool = 0;
    x = 0;
    r = f(&pool, &x, &x);
    return r;
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "an_open_member_cannot_be_lent_under_an_equal_name.c";
void poke(int32* pool, int32* q) {
    owns slot(pool, q);
} by { unfold(slot(pool, q)); step(); fold(slot(pool, q)); step_until(function.exit); close(); }
int32 f(int32* pool, int32* p, int32* q) {
    owns slot(pool, p);
    requires p == q;
    ensures result == 7;
} by {
    unfold(slot(pool, p));
    step();
    step();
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
