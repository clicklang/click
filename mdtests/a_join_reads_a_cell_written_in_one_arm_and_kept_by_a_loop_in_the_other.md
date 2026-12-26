# A join reads a cell written in one arm and kept by a loop in the other

Both arms leave `p[2] == 1`. The first still holds the cell as the write left
it; the second holds it as what the loop kept. While `q` is viewed, the join
compares the arms' cells, and a cell that holds one value in both is no
difference. A debug build once stopped here, because its own check of that
comparison counted the two as different.

```c filename=join.c
int join(int *p, int c, int *q) {
    p[2] = 1;
    p[0] = 2;
    if (c) {
    } else {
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
        false => { loop { owns p[0..1]; decreases 1; } }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
