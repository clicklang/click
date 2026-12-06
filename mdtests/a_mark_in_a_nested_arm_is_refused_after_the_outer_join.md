# A mark in a nested arm is refused after the outer join

Only the inner `true` arm marks `m`. The inner `branch` joins its arms and
drops `m`, and the outer join keeps it dropped, so `at(m, r)` after both
joins is refused naming the join, not as a mark that was never made.

```c filename=join.c
int g(int c, int d) {
    int r;
    r = 1;
    if (c) {
        if (d) { r = 2; }
    }
    return r;
}
```

```click
verifying "join.c";
int32 g(int32 c, int32 d) {
    ensures result == 1 or result == 2;
} by {
    step(); step();
    branch {
        true => {
            branch {
                true => { mark m; step(); }
                false => { }
            }
        }
        false => { }
    }
    have at(m, r) == 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: proof mark `m` was recorded inside one arm of a branch, so it is not available after the arms join
```
