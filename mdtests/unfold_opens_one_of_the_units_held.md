# `unfold` opens one of the units held

`unfold(w(0))` takes one of two units and leaves the other.

```c filename=unfold_opens_one_of_the_units_held.c
int g(int n) { return n; }
```

```click
verifying "unfold_opens_one_of_the_units_held.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    consumes 2 of w(0);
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
