# A loop may let a call write memory beside a local array

The accepted counterpart of
`a_loop_cannot_let_a_call_write_a_local_array_through_an_alias.md`: the call
writes the caller's `m`, so `x[0]` keeps its value.

```c filename=a_loop_may_let_a_call_write_memory_beside_a_local_array.c
extern void set(int32* p);
extern int32* pick(int32* p, int32* q);

int32 f(int32* m) {
    int32 x[2];
    int32 y[2];
    int32* a;
    int32 i;
    x[0] = 1;
    x[1] = 1;
    y[0] = 1;
    y[1] = 1;
    a = pick(x, y);
    i = 0;
    while (i < 2) {
        set(m);
        i = i + 1;
    }
    return x[0];
}
```

```click
verifying "a_loop_may_let_a_call_write_memory_beside_a_local_array.c";

extern void set(int32* p) {
    owns p[0..2];
}

extern int32* pick(int32* p, int32* q) {
    ensures result == p or result == q;
}

int32 f(int32* m) {
    owns m[0..2];
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
pass
```
