# A loop cannot swap one member for another

The body destroys `item(&x, a)` and creates `item(&x, b)`, so the count is the
same at the back edge, but the member the loop head holds is gone. A member with
an empty body is still a member that must be held.

```c filename=a_loop_cannot_swap_a_member_for_another.c
int run(int a, int b) {
    int x;
    int i;
    x = 0;
    i = 0;
    while (i < 3) {
        i = i + 1;
    }
    return x;
}
```

```click
authorized resource item(p: int32*, k: int32) {}
verifying "a_loop_cannot_swap_a_member_for_another.c";
int32 run(int32 a, int32 b) { ensures result == 0; } by {
    step(); step(); step(); step();
    create(authority(item(&x, _)));
    create(item(&x, a));
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        maintain by {
            destroy(item(&x, a));
            create(item(&x, b));
            step();
            close();
        }
    }
    destroy(item(&x, a));
    destroy(authority(item(&x, _)));
    step();
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
