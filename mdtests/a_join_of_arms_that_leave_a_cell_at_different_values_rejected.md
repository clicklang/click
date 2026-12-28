# A join keeps a cell its arms leave at different values unknown

The second arm leaves `p[2]` at 5 and the first at 1, so the join must see the
cell as changed although a loop follows the write.

```c filename=join.c
int join(int *p, int c, int *q) {
    p[2] = 1;
    p[0] = 2;
    if (c) {
    } else {
        p[2] = 5;
        while (1) {
            p[0] = 2;
            p[0] = 2;
            break;
        }
    }
    return 0;
}
```

```click
verifying "join.c";

int32 join(int32* p, int32 c, int32* q) {
    owns p[0..4];
    views q[0..2];
    ensures p[2] == 1;
} by {
    step();
    step();
    branch {
        true => {}
        false => { step(); loop { owns p[0..1]; decreases 1; } }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures p[2] == 1` failed
```
