# `fold` takes the body of each unit of a symbolic count

One `t(0)` is not the bodies of `n` of `w(0)`.

```c filename=fold_takes_the_body_of_each_symbolic_unit.c
int g(int n) { return n; }
```

```click
verifying "fold_takes_the_body_of_each_symbolic_unit.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    requires n > 0;
    consumes t(0);
    produces n of w(0);
} by {
    step_until(function.exit);
    fold(n of w(0));
    close();
}
```

```expect
fail: missing resource fact `n of t(0)`
```
