# A resource unfolded before its local ends releases it

`f` lends `x` through `cells(&x, 1)` and takes it back by unfolding both levels
before it returns, so the lifetime of `x` can end.

```c filename=main.c
void tc(int *p) { *p = 6; }
int f(void) { int x = 5; int y = 2; tc(&x); return y; }
```

```click
resource cells(p: int32*, n: int32) {
    if n > 0 { owns *p; owns cells(p + 1, n - 1); }
}
verifying "main.c";
void tc(int32* p) {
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
    step_until(statement(2).entry);
    fold(cells(&x + 1, 0));
    fold(cells(&x, 1));
    step();
    unfold(cells(&x, 1));
    unfold(cells(&x + 1, 0));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
