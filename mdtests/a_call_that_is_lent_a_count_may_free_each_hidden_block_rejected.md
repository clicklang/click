# A call that is lent a count may free each hidden block

`two` may free the blocks of both units and give back two others: its contract
names neither.

```c filename=t.c
void two(void);
int f(int *a, int *b) {
    two();
    return a == 0;
}
```

```click
verifying "t.c";

resource leaf(p: int32*) { owns p[0..1]; owns allocation(p, 4); }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }

extern void two() { owns 2 of r(0); }

int32 f(int32* a, int32* b) {
    consumes a[0..1];
    consumes allocation(a, 4);
    consumes b[0..1];
    consumes allocation(b, 4);
    produces 2 of r(0);
    ensures 0 == 0;
} by {
    fold(leaf(a));
    fold(r(0));
    fold(leaf(b));
    fold(r(0));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
