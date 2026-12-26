# `unfold` leaves no unit of a count that may be one

Opening one of `n` units leaves another only where `n >= 2`.

```c filename=unfold_leaves_no_unit_of_a_count_that_may_be_one.c
int g(int n) { return n; }
```

```click
verifying "unfold_leaves_no_unit_of_a_count_that_may_be_one.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    requires n >= 1;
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
fail: unproved; establish the facts and resources it needs
```
