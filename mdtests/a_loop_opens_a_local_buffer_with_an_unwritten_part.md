# A loop opens a local buffer with an unwritten part

Each pass opens the nested resource, lends out its unwritten bytes and folds it
again. Folded, those bytes give no authority to read them, so the pass ends where
it began.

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
        step(cells);
        cells[1] = i;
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
pass
```
