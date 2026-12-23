# A fold does not read a shadowed datatype parameter

The fold's accumulator and item are compared, not the equal datatype
parameters they shadow, so its value is 0: at the last item the comparison
is `1 == 2`. `a_c_binder_shadows_a_datatype_parameter.md` proves that value.

```click
spec enum Pair {
    Empty,
    Both(int32, int32),
}

theorem wrong_fold_value(x: Pair, y: Pair) {
    requires x == y;
    ensures (0..3).fold(0, |x, y| { if x == y { 1 } else { 0 } }) == 1 by {
        close();
    }
}
```

```expect
fail: `close()` failed
```
