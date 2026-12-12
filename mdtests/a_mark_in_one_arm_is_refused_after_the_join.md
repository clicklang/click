# A mark in one arm is refused after the join

Only the `true` arm marks `m`, so after the `branch` joins its arms no path
state carries `m` alike. `at(m, r)` is refused naming the join, not as a mark
that was never made.

```c filename=join.c
int g(int c) {
    int r;
    r = 1;
    if (c) { r = 2; }
    return r;
}
```

```click
verifying "join.c";
int32 g(int32 c) {
    ensures result == 1 or result == 2;
} by {
    step(); step();
    branch {
        true => { mark m; step(); }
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
