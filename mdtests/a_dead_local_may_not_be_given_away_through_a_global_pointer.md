# A dead local may not be given away through a global pointer

`f` stores `&x` in `g` and promises ownership of `*g` to its caller, but `x`
ends when `f` returns.

```c filename=main.c
int *g;
int f(void) { int x = 5; g = &x; return 0; }
```

```click
resource cell(p: int32*) { owns p[0..1]; }
verifying "main.c";
int32 f() {
    owns g;
    produces cell(g);
} by {
    step();
    step();
    step();
    fold(cell(&x));
    step_until(function.exit);
    close();
}
```

```expect
fail: the lifetime of local `x` ends while its complete storage is not owned here; unfold the resource that holds it before its scope ends
```
