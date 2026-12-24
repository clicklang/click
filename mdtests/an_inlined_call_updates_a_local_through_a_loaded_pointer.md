# An inlined call updates a local through a loaded pointer

`set_through` has no contract, so its store is `f`'s own. `f` returns 5, and
`result == 2` must fail.

```c filename=p.c
void touch(int *p) {
    *p = 6;
}

static inline void set_through(int **o, int v) {
    **o = v;
}

int f(void) {
    int x = 5;
    int y = 2;
    int *p = &y;
    touch(&x);
    set_through(&p, 5);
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

void touch(int32* p) {
    owns cells(p, 1);
} by {
    unfold(cells(p, 1));
    step();
    fold(cells(p, 1));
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
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
