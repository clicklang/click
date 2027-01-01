# A pointer that may be to an ended local is compared with null

The block of `t` ends after the arms join, so where `z` is `&t` it points to an ended local.
`a_pointer_to_an_ended_local_is_not_compared_with_null.md` refuses that comparison where the
pointer is known to be one. After the join `z` is a value of its own, and the comparison with
null gives a result on both paths.

```c filename=t.c
int f(int *q, int c) {
    int u = 0;
    int *z = q;
    {
        int t = 1;
        if (c) {
            z = &t;
        }
        u = t;
    }
    u = z == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(int32* q, int32 c) {
    owns *q;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    branch {
        true => { step(); }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
