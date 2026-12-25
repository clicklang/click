# A call updates a local a resource names through a loaded pointer

The write set comes from `cell(*o)`, and the caller holds `cell(&y)`. `f` returns
5, so `result == 2` must fail.

```c filename=p.c
void touch(int *p) {
    *p = 6;
}

void set_five(int **o) {
    **o = 5;
}

int f(void) {
    int x = 5;
    int y = 2;
    int *p = &y;
    touch(&x);
    set_five(&p);
    return y;
}
```

```click
verifying "p.c";

resource cells(p: int32*, n: int32) {
    if n > 0 {
        owns *p;
        owns cells(p + 1, n - 1);
    }
}

resource cell(p: int32*) {
    owns *p;
}

void touch(int32* p) {
    owns cells(p, 1);
} by {
    unfold(cells(p, 1));
    step();
    fold(cells(p, 1));
    step_until(function.exit);
    close();
}

void set_five(int32** o) {
    views *o;
    owns cell(*o);
} by {
    unfold(cell(*o));
    step();
    fold(cell(*o));
    step_until(function.exit);
    close();
}

int32 f() {
    ensures result == 2;
} by {
    step_until(statement(3).entry);
    fold(cells(&x + 1, 0));
    fold(cells(&x, 1));
    step();
    unfold(cells(&x, 1));
    fold(cell(&y));
    step();
    unfold(cell(&y));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
