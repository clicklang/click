# A loop cannot let a call write a local array through an alias

`set` writes two elements through `a`, which is `x` on one side of the proof's
case split. The fact that says so is gone when the pass ends, and the loop head
kept `x[0] == 1`.

```c filename=a_loop_cannot_let_a_call_write_a_local_array_through_an_alias.c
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
        set(a);
        i = i + 1;
    }
    return x[0];
}
```

```click
verifying "a_loop_cannot_let_a_call_write_a_local_array_through_an_alias.c";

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
        invariant a == x or a == y;
        decreases 2 - i;
        maintain by {
            if a == x {
                step();
            } else {
                have a == y by close();
                step();
            }
            step();
            close();
        }
    }
}
```

```expect
fail: the loop body writes a local object through a pointer
```
