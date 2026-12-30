# A loop does not read the unwritten part of a local buffer

`cells[2]` was written before the loop, but a pass before this one may have left
it unwritten.

```c filename=a.c
void step(int *cells);
int f(int n) {
    int cells[4];
    int i;
    cells[0] = 1;
    cells[1] = 1;
    cells[2] = 1;
    cells[3] = 1;
    for (i = 0; i < n; i++) {
        cells[1] = cells[2];
        step(cells);
    }
    return cells[0];
}
```

```click
resource spare(p: int32*) { owns uninitialized(p[2..4]); }
resource buffer(p: int32*) { owns p[0..2]; owns spare(p); }

extern void step(int32* cells) {
    consumes uninitialized(cells[2..4]);
    produces uninitialized(cells[2..4]);
}

verifying "a.c";
int32 f(int32 n) {
    requires 0 <= n;
    ensures result == result;
} by {
    step_until(loop(0).entry);
    fold(spare(cells));
    fold(buffer(cells));
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
        owns buffer(cells);
        maintain by {
            unfold(buffer(cells));
            unfold(spare(cells));
            step();
            step();
            fold(spare(cells));
            fold(buffer(cells));
            step();
            close();
        }
    }
    unfold(buffer(cells));
    unfold(spare(cells));
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
