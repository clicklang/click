# A nested logical arm can continue a loop privately

One logical arm executes the C continue directly. Its sibling takes the
same jump after a written finish. Both paths owe preservation and decrease,
and neither owes the C branch interface.

```c filename=branch_arm_continue.c
int count_down(int n, int flag) {
    while (n > 0) {
        if (flag == 0) {
            n--;
            continue;
        }
        n--;
    }
    return n;
}
```

```click
verifying "branch_arm_continue.c";

int32 count_down(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            branch ensuring { fact flag != 0; } {
                true => {
                    cases {
                        n == 1 => { step(); step(); }
                        n != 1 => { step(); finish(); step(); }
                    }
                }
                false => {}
            }
            have flag != 0 by close();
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
