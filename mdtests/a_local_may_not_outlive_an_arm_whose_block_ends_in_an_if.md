# A local may not outlive an arm whose block ends in an `if`

Leaving the inner block also leaves the arm, and ends `x`.

```c filename=a_local_may_not_outlive_an_arm_whose_block_ends_in_an_if.c
int f(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &x;
        {
            if (n > 5) {
                return 0;
            }
        }
    }
    return *p;
}
```

```click
verifying "a_local_may_not_outlive_an_arm_whose_block_ends_in_an_if.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
fail: invalid memory access
```
