# A later `finish()` cannot change the goal of an earlier `close()`

The first arm still owes the interface when its `close()` runs.

```click
spec enum Side { Left, Right }

theorem finish_after_close(side: Side, n: int32) {
    requires side == Side::Left implies n == 0;
    requires side == Side::Right implies n == 1;
    ensures n == 0 or n == 1 by {
        match side ensuring { fact n == 1; } {
            Side::Left => { close(); finish(); },
            Side::Right => {},
        }
    }
}
```

```expect
fail: could not establish `n == 1`
```
