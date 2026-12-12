# Two returning arms leave no continuation

```c filename=sign.c
int sign(int x) {
    if (x < 0) {
        return -1;
    } else {
        return 1;
    }
}
```

```click
verifying "sign.c";

int sign(int x) {
    ensures result == -1 or result == 1;
} by {
    if x < 0 {
        step_until(function.exit);
    } else {
        step_until(function.exit);
    }
    have result == -1 or result == 1;
    close();
}
```

```expect
fail: no `if` arm reaches the continuation
```
