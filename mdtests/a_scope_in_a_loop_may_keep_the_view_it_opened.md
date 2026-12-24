# A scope in a loop may keep the view it opened

The scope reads through the view `slot(z)` already held and stores no other,
so closing it leaves the resource as it was. `run` also owns `*y`, which the
slot does not view.

```c filename=a_scope_in_a_loop_may_keep_the_view_it_opened.c
int run(int **z, int *y) {
    int i = 0;
    int s = 0;
    while (i < 1) {
        s = **z;
        i = i + 1;
    }
    *y = 7;
    return s;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "a_scope_in_a_loop_may_keep_the_view_it_opened.c";

int32 run(int32** z, int32* y) {
    owns slot(z);
    owns *y;
} by {
    step();
    step();
    step();
    step();
    loop {
        owns slot(z);
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
        maintain by {
            with(slot(z)) {
                step();
            }
            step();
            close();
        }
    }
    step();
    step();
    close();
}
```

```expect
pass
```
