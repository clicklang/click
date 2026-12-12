# A C branch arm can return from the function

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
