# A `break` from a branch's last `switch` records the branch's exit

The `switch` is the last statement of the `if` arm, so its `break` completes
the `if` as well, and `at(statement(1).exit, r)` names `r` where it resumes.

```c filename=branch_exit.c
int f(int n) {
    int r = 0;
    if (n) {
        r = 1;
        switch (n) {
        case 1:
            r = 2;
            break;
        default:
            r = 3;
        }
    }
    r = r + 7;
    return r;
}
```

```click
verifying "branch_exit.c";

int32 f(int32 n) {
    requires n == 1;
    ensures result == 9;
} by {
    step_until(function.exit);
    have at(statement(1).exit, r) == 2 by close();
    close();
}
```

```expect
pass
```
