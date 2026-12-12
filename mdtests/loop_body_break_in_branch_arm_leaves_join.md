# A C branch arm can break while its sibling falls through

A break reaches the loop exit directly. The fallthrough arm alone checks
the branch interface and runs the rest of the iteration.

```c filename=branch_arm_break.c
int32 branch_arm_break(int32 n) {
    int32 i = n;

    while (true) {
        if (i == 3) {
            break;
        }
        i = 3;
    }
    return i;
}
```

```click
verifying "branch_arm_break.c";

int32 branch_arm_break(int32 n) {
    requires 0 <= n and n <= 3;
    ensures result == 3;
} by {
    step();
    step();
    loop {
        invariant i >= 0;
        invariant i <= 3;
        decreases 3 - i;

        initialize by close();
        maintain by {
            branch ensuring { fact i != 3; } { true => { step(); } false => { } }
            have i != 3 by close();
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
