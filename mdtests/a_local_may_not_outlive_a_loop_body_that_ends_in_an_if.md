# A local may not outlive a loop body that ends in an `if`

The path that falls through the last `if` finishes the pass and ends `x`.

```c filename=a_local_may_not_outlive_a_loop_body_that_ends_in_an_if.c
int f(int n) {
    int y = 7;
    int* p = &y;
    for (int i = 0; i < 1; i++) {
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
verifying "a_local_may_not_outlive_a_loop_body_that_ends_in_an_if.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
fail: invalid memory access
```
