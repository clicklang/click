# `unfold` opens one unit of a symbolic count

One of at least two units is opened, so at least one is left.

```c filename=unfold_opens_one_unit_of_a_symbolic_count.c
int g(int n) { return n; }
```

```click
verifying "unfold_opens_one_unit_of_a_symbolic_count.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    requires n >= 2;
    consumes n of w(0);
    produces w(0);
    produces t(0);
} by {
    step_until(function.exit);
    unfold(w(0));
    close();
}
```

```expect
pass
```
