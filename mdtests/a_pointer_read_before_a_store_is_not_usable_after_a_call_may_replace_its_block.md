# A pointer read before a store is not usable after a call may replace its block

`renew` may free the block in the box and store a new one. The store to `*n` in
between did not change `b->p`.

```c filename=t.c
struct box { int *p; };
void renew(struct box *b);
int f(struct box *b, int *n) {
    int *old = b->p;
    *n = 1;
    renew(b);
    return old == 0;
}
```

```click
verifying "t.c";
resource held(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
extern void renew(struct box* b) { owns held(b); }
int32 f(struct box* b, int32* n) {
    owns held(b);
    owns *n;
    ensures 0 == 0;
} by {
    unfold(held(b));
    step();
    step();
    fold(held(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
