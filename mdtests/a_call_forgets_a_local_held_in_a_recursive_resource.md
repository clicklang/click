# A call forgets a local held in a recursive resource

`touch` may write the local through the resource it borrows. The memory of a
recursive resource has no written range, and `y` is forgotten all the same, so
it need not still be 1.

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
}

int32 f() {
    ensures result == 1;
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
fail: result == 1
```
