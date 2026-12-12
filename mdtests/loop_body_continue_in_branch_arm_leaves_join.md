# A C branch arm can continue the loop privately

A continue goes straight to preservation and decrease. The sibling owes
the interface after completing its own branch body.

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
                true => { step(); step(); }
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
