# Each arm of a bare proof `if` runs to function exit

The `then` arm needs extra reasoning before it returns. That reasoning is
written inside the arm. Both arms step to function exit and close their
claims independently.

```c filename=proof_if_one_arm_returns_and_the_other_continues.c
int32 pick(int32 x) {
    if (x == 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "proof_if_one_arm_returns_and_the_other_continues.c";

int32 pick(int32 x) {
    ensures result == 0 or result == 1;
} by {
    if x != 0 {
        have x != 0 by close();
        step();
        step();
        step();
        close();
    } else {
        step();
        step();
        close();
    }
}
```

```expect
pass
```
