# A `break` in a `branch` arm leaves only the inner loop

The proof steps through the inner loop inside a proof of the outer one. The arm
that breaks belongs to the inner loop, so the code after that loop still runs
and `f` returns 1. The arm holds no frame of the inner loop: it has to
`finish()` before the `break`, which cannot count as an exit of the outer loop.
`mdtests/a_finished_arm_breaks_out_of_the_inner_loop.md` is the true claim.

```c filename=a_break_in_a_branch_arm_leaves_only_the_inner_loop.c
int32 f(int32 p) {
    while (true) {
        while (true) {
            if (p != 0) break;
            return 1;
        }
        return 1;
    }
    return 0;
}
```

```click
verifying "a_break_in_a_branch_arm_leaves_only_the_inner_loop.c";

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
