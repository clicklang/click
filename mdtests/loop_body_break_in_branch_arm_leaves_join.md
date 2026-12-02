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

A return owes the function's postcondition. The ordinary loop exit owes
the loop interface. The continuing branch arm owes its own interface.

```c filename=branch_arm_return.c
int run(int n) {
    int i = 0;
    while (i < n) {
        if (i == 2) { return 7; }
        i++;
    }
    return i;
}
```

```click
verifying "branch_arm_return.c";

int32 run(int32 n) {
    requires n == 5;
    ensures result == 5 or result == 7;
} by {
    step();
    step();
    loop ensuring { fact i == 5; } {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;
        otherwise { have i == 5; }
        maintain by {
            branch ensuring { fact i != 2; } {
                true => {
                    step();
                    have result == 7;
                    close();
                }
                false => {}
            }
            have i != 2 by close();
            step();
        }
    }
    step();
    have result == 5;
    close();
}
```

```expect
pass
```
