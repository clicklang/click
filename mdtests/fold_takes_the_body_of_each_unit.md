# `fold` takes the body of each unit

One `t(0)` is the body of one `w(0)`.

```c filename=fold_takes_the_body_of_each_unit.c
int g(int n) { return n; }
```

```click
verifying "fold_takes_the_body_of_each_unit.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes t(0);
    produces 2 of w(0);
} by {
    step_until(function.exit);
    fold(2 of w(0));
    close();
}
```

```expect
fail: missing resource fact `2 of t(0)`
```
