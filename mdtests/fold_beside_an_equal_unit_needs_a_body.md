# `fold` beside an equal unit needs a body

The `w(0)` already held does not supply the body of another.

```c filename=fold_beside_an_equal_unit_needs_a_body.c
int g(int n) { return n; }
```

```click
verifying "fold_beside_an_equal_unit_needs_a_body.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes w(0);
    produces 2 of w(0);
} by {
    step_until(function.exit);
    fold(w(0));
    close();
}
```

```expect
fail: missing resource fact `t(0)`
```
