# A loop cannot let an inner loop write a local array through an alias

The inner loop's `owns` clause names `x` as `a`. The outer loop head kept
`x[0] == 1`; `f` returns 7.

```c filename=a_loop_cannot_let_an_inner_loop_write_a_local_array_through_an_alias.c
extern int32* same(int32* p);

int32 f(int32* m) {
    int32 x[2];
    int32* a;
    int32 i;
    int32 j;
    x[0] = 1;
    x[1] = 1;
    a = same(x);
    i = 0;
    while (i < 2) {
        j = 0;
        while (j < 2) {
            a[0] = 7;
            j = j + 1;
        }
        i = i + 1;
    }
    return x[0];
}
```

```click
verifying "a_loop_cannot_let_an_inner_loop_write_a_local_array_through_an_alias.c";

extern int32* same(int32* p) {
    ensures result == p;
}

int32 f(int32* m) {
    owns m[0..1];
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
        maintain by {
            step();
            loop {
                owns a[0..2];
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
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
