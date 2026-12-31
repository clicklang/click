# A call that is lent a count leaves the pointers of the other units

The caller holds three units and lends two. It keeps the third, folded last,
so `two` cannot free `d`.

```c filename=t.c
void two(void);
int f(int *a, int *b, int *d) {
    two();
    return d == 0;
}
```

```click
verifying "t.c";

resource leaf(p: int32*) { owns p[0..1]; owns allocation(p, 4); }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }

extern void two() { owns 2 of r(0); }

int32 f(int32* a, int32* b, int32* d) {
    consumes a[0..1];
    consumes allocation(a, 4);
    consumes b[0..1];
    consumes d[0..1];
    consumes allocation(d, 4);
    consumes allocation(b, 4);
    produces 3 of r(0);
    ensures 0 == 0;
} by {
    fold(leaf(a));
    fold(r(0));
    fold(leaf(b));
    fold(r(0));
    fold(leaf(d));
    fold(r(0));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
