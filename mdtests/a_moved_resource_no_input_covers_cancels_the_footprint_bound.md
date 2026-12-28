# A moved resource no input covers cancels the footprint bound

`hide` keeps `y[0..1]`, and `give` hands it back as `box(*p)` having been lent
only `*p`. It may write `y`, so its footprint is not separate from `y`.

```c filename=moved_output.c
void hide(int *y);
void give(int **p, int *y);

int f(int **p, int *y) {
    hide(y);
    give(p, y);
    return 0;
}
```

```click
verifying "moved_output.c";

resource box(q: int32*) { owns *q; }

extern void hide(int32* y) {
    consumes *y;
}

extern void give(int32** p, int32* y) {
    owns *p;
    produces box(*p);
    ensures *p == y;
    ensures *y == 9;
}

int32 f(int32** p, int32* y) {
    owns *p;
    consumes *y;
    produces box(*p);
    requires separate(memory(*y), memory(*p));
    ensures result == 0;
} by {
    step();
    step();
    have separate(statement(1).footprint, memory(*y)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: separate(region(1).footprint, memory(y[0]))
```
