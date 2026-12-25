# A loop cannot write memory gained after function entry unnoticed

A loop with no `owns` clause inherits the memory the function's contract owns,
here `m`. The function gained `p` later, from `malloc`, so that write set does not
cover it. The loop head used to keep `p[0] == 1` although the body writes 7 there,
and the false contract verified: `f` returns 7 whenever `malloc` succeeds.

```c filename=a_loop_cannot_write_memory_gained_after_function_entry_unnoticed.c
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
        p[0] = 7;
        i = i + 1;
    }
    r = p[0];
    free(p);
    return r;
}
```

```click
verifying "a_loop_cannot_write_memory_gained_after_function_entry_unnoticed.c";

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
fail: the loop body may write memory the function gained after it was entered
```
