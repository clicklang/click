# A local held in a recursive resource is read after a call

`touch` borrows the local through a recursive resource and leaves 5 in it. The
call forgets the 1 `y` held, and `f` returns what the contract states.

```c filename=touch_local.c
void touch(int *p);

int f(void) {
    int y = 1;
    touch(&y);
    return y;
}
```

```click
verifying "touch_local.c";

resource cells(p: int32*, n: int32) {
    if n > 0 {
        owns *p;
        owns cells(p, n - 1);
    }
}

extern void touch(int32* p) {
    owns cells(p, 1);
    ensures *p == 5;
}

int32 f() {
    ensures result == 5;
} by {
    step();
    step();
    fold(cells(&y, 0));
    fold(cells(&y, 1));
    step();
    unfold(cells(&y, 1));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
