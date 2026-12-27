# `unfold` and `fold` make no new unit

Two units opened and closed one at a time are still two.

```c filename=unfold_and_fold_make_no_new_unit.c
int g(int n) { return n; }
```

```click
verifying "unfold_and_fold_make_no_new_unit.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes 2 of w(0);
    produces 3 of w(0);
} by {
    step_until(function.exit);
    unfold(w(0));
    fold(w(0));
    unfold(w(0));
    fold(w(0));
    close();
}
```

```expect
fail: unproved; establish the facts and resources it needs
```
