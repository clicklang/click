# A mark both arms record differently is refused after the join

Each arm marks `m` on its own path, the `true` arm after `r = 2;` and the
`false` arm without it, so the two states differ. After the `branch` joins
its arms `m` is not one point, and `at(m, r)` is refused naming the join.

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
        true => { step(); mark m; }
        false => { mark m; }
    }
    have at(m, r) >= 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: both arms of a branch recorded proof mark `m`, each on its own path, so after the arms join it is not one point
```
