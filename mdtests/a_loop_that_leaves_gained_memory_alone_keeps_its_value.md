# A loop that leaves gained memory alone keeps its value

The function owns the allocation `p` where the loop is entered, but the body
writes only `m`, which the contract owns. `p[0]` keeps its value across the loop
with no invariant or `owns` clause.

```c filename=a_loop_that_leaves_gained_memory_alone_keeps_its_value.c
int32 f(int32* m) {
    int32* p;
    int32 r;
    int32 i;
    p = malloc(4);
    if (p == 0) {
        return 1;
    }
    p[0] = 1;
    i = 0;
    while (i < 3) {
        m[0] = 2;
        i = i + 1;
    }
    r = p[0];
    free(p);
    return r;
}
```

```click
verifying "a_loop_that_leaves_gained_memory_alone_keeps_its_value.c";

int32 f(int32* m) {
    owns m[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    branch ensuring {
        fact 1 == 1;
    } {
        true => {
            step();
            close();
        }
        false => {
        }
    }
    step();
    step();
    loop {
        invariant i >= 0 and i <= 3;
        decreases 3 - i;
    }
}
```

```expect
pass
```
