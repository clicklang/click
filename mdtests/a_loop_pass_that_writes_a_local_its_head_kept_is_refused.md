# A loop pass that writes a local its head kept is refused

The head looks for locals the body writes by the names it stores through. It
does not follow `a` through the conditional, so it keeps `x == 1`. The end of
the pass has to refuse the write: `f` returns 7.

```c filename=alias.c
extern int32* same(int32* p);
int32 f(void) {
    int32 x = 1;
    int32* a = same(&x);
    int32* b = 0;
    int32 i = 0;
    while (i < 2) {
        b = (i == 0) ? a : a;
        b[0] = 7;
        i = i + 1;
    }
    return x;
}
```

```click
verifying "alias.c";

extern int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the loop body writes the local `x` through a pointer
```
