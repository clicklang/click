# A local unfolded before its function ends is released

A local may pass through a resource, on an early return as on the last one, when
its owner is back by the time its lifetime ends.

```c filename=a_local_unfolded_before_its_function_ends_is_released.c
int use(int c) {
    int a[2];
    a[0] = 5;
    a[1] = 6;
    if (c) return a[0];
    return a[1];
}
```

```click
verifying "a_local_unfolded_before_its_function_ends_is_released.c";

resource cell(p: int32*) {
    owns *p;
}

int32 use(int32 c) {
    ensures result >= 5;
} by {
    step();
    step();
    step();
    fold(cell(a));
    unfold(cell(a));
    if c != 0 {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
