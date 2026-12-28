# A resource still folded over a local stops the local's scope from ending

`cells(&x, 1)` owns `x` when `f` returns, so the lifetime of `x` cannot end
there. The proof must unfold it first.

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
    step_until(function.exit);
    close();
}
```

```expect
fail: the lifetime of local `x` ends while its complete storage is not owned here; unfold the resource that holds it before its scope ends
```
