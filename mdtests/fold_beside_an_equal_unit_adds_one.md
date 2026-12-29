# `fold` beside an equal unit adds one

`fold(w(0))` takes the `t(0)` in hand and makes a second unit.

```c filename=fold_beside_an_equal_unit_adds_one.c
int g(int n) { return n; }
```

```click
verifying "fold_beside_an_equal_unit_adds_one.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes w(0);
    consumes t(0);
    produces 2 of w(0);
} by {
    step_until(function.exit);
    fold(w(0));
    close();
}
```

```expect
pass
```
