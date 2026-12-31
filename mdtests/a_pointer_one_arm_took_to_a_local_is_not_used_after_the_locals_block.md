# A pointer one arm took to a local is not used after the local's block

The block of `t` ends after the arms join, so where `z` is `&t` it points to an ended
local.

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
    ensures 0 == 0;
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
fail: use of a pointer into a freed allocation
```
