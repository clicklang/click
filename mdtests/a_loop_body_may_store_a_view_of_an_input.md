# A loop body may store a view of an input

`run` receives `*y` as a view, so it cannot write or free it while `slot(z)`
views it.

```c filename=a_loop_body_may_store_a_view_of_an_input.c
int run(int **z, int *y) {
    int i = 0;
    while (i < 1) {
        *z = y;
        i = i + 1;
    }
    return **z;
}
```

```click
resource slot(z: int32**) {
    owns *z;
    views **z;
}

verifying "a_loop_body_may_store_a_view_of_an_input.c";

int32 run(int32** z, int32* y) {
    consumes slot(z);
    views *y;
    requires separate(memory(z[0..1]), memory(y[0..1]));
    produces *z;
} by {
    step();
    step();
    loop {
        owns slot(z);
        invariant 0 <= i and i <= 1;
        decreases 1 - i;
        maintain by {
            unfold(slot(z));
            step();
            fold(slot(z));
            step();
            close();
        }
    }
    unfold(slot(z));
    step();
    close();
}
```

```expect
pass
```
