# A loop body cannot lend a member opened outside it

The member is opened before the loop, and the body lends it as
`slot(pool, q)` with `p == q`. The invariant `p[0] == 7` would survive a call
that stores 9.

```c filename=a_loop_body_cannot_lend_a_member_opened_outside_it.c
void poke(int* pool, int* q) { q[0] = 9; }
int f(int* pool, int* p, int* q) {
    int i;
    p[0] = 7;
    i = 0;
    while (i < 1) {
        poke(pool, q);
        i = i + 1;
    }
    return p[0];
}
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "a_loop_body_cannot_lend_a_member_opened_outside_it.c";
void poke(int32* pool, int32* q) {
    owns slot(pool, q);
} by { unfold(slot(pool, q)); step(); fold(slot(pool, q)); step_until(function.exit); close(); }
int32 f(int32* pool, int32* p, int32* q) {
    requires p == q;
    owns slot(pool, p);
    ensures result == 7;
} by {
    step();
    unfold(slot(pool, p));
    step(); step();
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
        invariant p[0] == 7;
        maintain by { step(); step(); close(); }
    }
    have p[0] == 7;
    step();
    fold(slot(pool, p));
    close();
}
```

```expect
fail: population body is open
```
