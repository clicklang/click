# `fold` builds as many units as it takes bodies

`n` of `t(0)` are the bodies of `n` of `w(0)`.

```c filename=fold_builds_as_many_units_as_it_takes_bodies.c
int g(int n) { return n; }
```

```click
verifying "fold_builds_as_many_units_as_it_takes_bodies.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
int32 g(int32 n) {
    requires n > 0;
    consumes n of t(0);
    produces n of w(0);
} by {
    step_until(function.exit);
    fold(n of w(0));
    close();
}
```

```expect
pass
```
