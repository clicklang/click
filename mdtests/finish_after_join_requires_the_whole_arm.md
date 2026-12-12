# A finishing proof covers the whole arm

The prefix proves the interface on the `n == 0` path and learns `n == 1`
on the remaining path. The enclosing goal after `finish()` must hold on
both paths.

```click
spec enum Side { Left, Right }

theorem finish_after_a_partial_join(side: Side, n: int32) {
    requires n == 0 or n == 1;
    requires side == Side::Right implies n == 1;
    ensures n == 1 by {
        match side ensuring { fact n >= 0; } {
            Side::Left => {
                if n == 0 {
                    close();
                } else {
                    have n == 1 by close();
                }
                finish();
                close();
            },
            Side::Right => {},
        }
    }
}
```

```expect
fail: could not establish `n == 1`
```
