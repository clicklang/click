# A local may not outlive an arm whose `switch` ends in an `if`

The last case ends in an `if`. Its path without a statement leaves the switch
and the arm together, and ends `x`.

```c filename=a_local_may_not_outlive_an_arm_whose_switch_ends_in_an_if.c
int f(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &x;
        switch (n) {
        case 5:
            return 0;
        default:
            if (n > 7) {
                return 0;
            }
        }
    }
    return *p;
}
```

```click
verifying "a_local_may_not_outlive_an_arm_whose_switch_ends_in_an_if.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
fail: invalid memory access
```
