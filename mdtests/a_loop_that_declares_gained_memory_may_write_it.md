# A loop that declares gained memory may write it

The accepted counterpart of
`a_loop_cannot_write_memory_gained_after_function_entry_unnoticed.md`. The loop
declares the allocation, so its head forgets `p[0]` and the invariant carries what
is known about it.

```c filename=a_loop_that_declares_gained_memory_may_write_it.c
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
        p[0] = p[0];
        i = i + 1;
    }
    r = p[0];
    free(p);
    return r;
}
```

```click
verifying "a_loop_that_declares_gained_memory_may_write_it.c";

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
        owns p[0..1];
        invariant p[0] == 1;
        invariant i >= 0 and i <= 3;
        decreases 3 - i;
    }
}
```

```expect
pass
```
