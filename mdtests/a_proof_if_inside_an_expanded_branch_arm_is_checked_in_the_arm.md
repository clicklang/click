# A logical case can enter a C branch

The outer proof cases establish whether both operands of the C condition
hold. The first step in the positive case enters the C body. Its nested
`branch` checks the test on `y`, then both paths return privately.

```c filename=a_proof_if_inside_an_expanded_branch_arm_is_checked_in_the_arm.c
int32 nested(int32 x, int32 y) {
    int32 r;
    r = 0;
    if (0 <= x && x < 4) {
        if (y) {
            r = 1;
        }
    }
    return r;
}
```

```click
verifying "a_proof_if_inside_an_expanded_branch_arm_is_checked_in_the_arm.c";

int32 nested(int32 x, int32 y) {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    if 0 <= x {
        if at(region(2).entry, x) < at(region(2).entry, 4) {
            step();
            branch {
                true => { finish(); step(); step(); close(); }
                false => { finish(); step(); close(); }
            }
        } else {
            step();
            step();
            step();
            close();
        }
    } else {
        step();
        step();
        step();
        close();
    }
}
```

```expect
pass
```
