# A back edge is not a point

`loop(i).back_edge` is an execution target, not a region with an entry
and an exit, so `at(loop(0).back_edge, n)` is a syntax error.

```c filename=drain.c
int drain(int n) {
    while (n > 0) {
        n = n - 1;
    }
    return n;
}
```

```click
verifying "drain.c";
int32 drain(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        decreases n;
        invariant n >= 0;
        maintain by {
            step();
            have at(loop(0).back_edge, n) >= 0 by close();
        }
    }
}
```

```expect
fail: expected program point kind `entry` or `exit`, got `back_edge`
```
