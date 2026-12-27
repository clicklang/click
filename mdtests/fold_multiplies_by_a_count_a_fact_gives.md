# `fold` multiplies by a count a fact gives

`n` is a parameter known to be 2, and each `w3(0)` holds three of `t(0)`.

```c filename=fold_multiplies_by_a_count_a_fact_gives.c
int g(int n) { return n; }
```

```click
verifying "fold_multiplies_by_a_count_a_fact_gives.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
resource w3(k: int32) { owns 3 of t(k); }
int32 g(int32 n) {
    requires n == 2;
    consumes 6 of t(0);
    produces n of w3(0);
} by {
    step_until(function.exit);
    fold(n of w3(0));
    close();
}
```

```expect
pass
```
