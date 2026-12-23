# A local may not outlive an arm that ends in an empty `if`

Neither path of the inner `if` has a statement. Both leave the arm and end `x`.

```c filename=a_local_may_not_outlive_an_arm_that_ends_in_an_empty_if.c
int f(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &x;
        if (n > 5) {
        }
    }
    return *p;
}
```

```click
verifying "a_local_may_not_outlive_an_arm_that_ends_in_an_empty_if.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
fail: invalid memory access
```
