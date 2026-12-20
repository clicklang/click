# A matching name and signature cannot substitute another unit's helper

```c filename=first.c
static inline int helper(void) { return 1; }
```

```c filename=second.c
static inline int helper(void) { return 2; }
```

```click
verifying "first.c" as first;
verifying "second.c" as second;
int32 first::helper() { ensures result == 1; }
int32 second::helper() { ensures result == 2; }
contract int32 ReturnsOne() { ensures result == 1; }
theorem wrong_target() executes first::helper() {
    ensures ReturnsOne(&second::helper) by { step_until(function.exit); close(); }
}
```

```expect
fail: the conclusion must describe the executed function
```
