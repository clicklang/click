# A loop cannot write a global its function does not own

`h` writes `g` in a loop, and its contract does not own `g`. If `h` verified, `f`
could prove it returns 1. It returns 7.

```c filename=a_loop_cannot_write_a_global_its_function_does_not_own.c
int32 g = 1;

void h(int32* m) {
    int32 done;
    done = 0;
    while (done == 0) {
        g = 7;
        done = 1;
    }
}

int32 f(int32* m) {
    g = 1;
    h(m);
    return g;
}
```

```click
verifying "a_loop_cannot_write_a_global_its_function_does_not_own.c";

void h(int32* m) {
    owns m[0..1];
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= done and done <= 1;
        decreases 1 - done;
    }
}

int32 f(int32* m) {
    owns g;
    owns m[0..1];
    ensures result == 1;
}
```

```expect
fail: missing resource fact `owns g[0..1]`
```
