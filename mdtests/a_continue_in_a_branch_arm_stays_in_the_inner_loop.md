# A `continue` in a `branch` arm stays in the inner loop

The inner loop's `continue` is not the outer loop's back edge. The code after the
inner loop returns 1 for every `p`.

```c filename=a_continue_in_a_branch_arm_stays_in_the_inner_loop.c
int32 f(int32 p) {
    int32 i = 0;
    while (i < 1) {
        i = i + 1;
        int32 j = 0;
        while (j < 1) {
            j = j + 1;
            if (p != 0) continue;
        }
        return 1;
    }
    return 0;
}
```

```click
verifying "a_continue_in_a_branch_arm_stays_in_the_inner_loop.c";

int32 f(int32 p) {
    ensures p != 0 implies result == 0;
} by {
    step();
    step();
    loop {
        invariant 0 <= i and i <= 1;
        invariant p == 0 implies i == 0;
        decreases 1 - i;
        maintain by {
            step();
            step();
            step();
            step();
            step();
            branch {
                true => { step(); }
                false => { finish(); step_until(function.exit); close(); }
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: this statement leaves the `branch` arm
```
