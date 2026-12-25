# A local may not outlive an `else if` arm that ends in an `if`

The arm's last statement is an `if` whose path without a statement leaves the
arm. `x` dies there, so `*p` afterwards reads a dead object.

```c filename=a_local_may_not_outlive_an_else_if_arm_that_ends_in_an_if.c
int f(int n) {
    int y = 7;
    int* p = &y;
    if (n > 9) {
        n = 1;
    } else if (n > 0) {
        int x = 7;
        p = &x;
        if (n > 5) {
            return 0;
        }
    }
    return *p;
}
```

```click
verifying "a_local_may_not_outlive_an_else_if_arm_that_ends_in_an_if.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
fail: invalid memory access
```
