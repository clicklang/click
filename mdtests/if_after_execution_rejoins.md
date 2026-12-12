# A bare proof `if` at function exit rejoins

Both arms prove the same bound at the returned state. The final closer runs
once at that state.

```c filename=if_after_execution_rejoins.c
int32 f(int32 n) {
    return n;
}
```

```click
verifying "if_after_execution_rejoins.c";

int32 f(int32 n) {
    requires 0 <= n;
    requires n <= 10;
    ensures result <= 10;
    ensures result >= 0;
} by {
    step_until(function.exit);
    if n < 5 {
        have n <= 10 by close();
    } else {
        have n <= 10 by close();
    }
    close();
}
```

```expect
pass
```
