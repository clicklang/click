# A mark in one arm is unknown after the join

Only the `true` arm marks `m`, so after the `branch` joins its arms no path
state carries `m` alike and `at(m, r)` is an unknown mark.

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
fail: unknown proof mark `m`
```
