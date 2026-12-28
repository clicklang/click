# An exit folds only the units missing

The function holds one `w(0)` and the body of another when it returns two.

```c filename=an_exit_folds_only_the_units_missing.c
int g(int n) { return n; }
```

```click
verifying "an_exit_folds_only_the_units_missing.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes w(0);
    consumes t(0);
    produces 2 of w(0);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
