# A named contract selects the helper from its defining translation unit

```c filename=first.c
static inline int helper(void) { return 1; }
int first_use(void) { return helper(); }
```

```c filename=second.c
static inline int helper(int x) { return x; }
int second_use(void) { return helper(2); }
```

```click
verifying "first.c" as first;
verifying "second.c" as second;
int32 first::helper() { ensures result == 1; }
int32 second::helper(int32 x) { ensures result == x; }

contract int32 ReturnsOne() { ensures result == 1; }
theorem first_returns_one() executes first::helper() {
    ensures ReturnsOne(&first::helper) by {
        step_until(function.exit);
        close();
    }
}

int32 first_use() { ensures result == 1; } by {
    apply(first_returns_one());
    step(ReturnsOne);
    step_until(function.exit);
    close();
}
int32 second_use() { ensures result == 2; }
```

```expect
pass
```
