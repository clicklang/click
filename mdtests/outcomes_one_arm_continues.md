# The live call outcome keeps the continuation

The first throw leaves the function and proves its own exceptional claim.
Only the returned arm runs the following tactics. Those tactics use the
returned arm's fact about the value of `y`.

```c filename=outcomes_one_arm_continues.c
int32 helper(int32 x) { return x; }
int32 caller(int32 x) {
    int32 y = helper(x);
    int32 z = helper(y);
    return z;
}
```

```click
verifying "outcomes_one_arm_continues.c";

int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int32 caller(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    step();
    outcomes {
        returned => { }
        threw => { finish(); close(); }
    }
    step();
    step();
    have y == x;
    outcomes {
        returned => {
            step();
            step();
            close();
        }
        threw => { close(); }
    }
}
```

```expect
pass
```
