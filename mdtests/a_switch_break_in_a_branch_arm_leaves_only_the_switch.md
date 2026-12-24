# A `switch` break in a `branch` arm leaves only the `switch`

The `break` belongs to the `switch`, so the `return 1` after it runs. It is not
an exit of the loop being proved.

```c filename=a_switch_break_in_a_branch_arm_leaves_only_the_switch.c
int32 f(int32 p) {
    while (true) {
        switch (1) {
        case 1:
            if (p != 0) break;
            return 1;
        }
        return 1;
    }
    return 0;
}
```

```click
verifying "a_switch_break_in_a_branch_arm_leaves_only_the_switch.c";

int32 f(int32 p) {
    ensures p != 0 implies result == 0;
} by {
    loop {
        decreases 1;
        maintain by {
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
