# A branch does not prove its comparison's requirement

Inside the arm `a == q` is known, and `a == q` would meet the requirement of
`a == q`. The requirement has to hold before the comparison is made.

```c filename=t.c
int f(int *a, int *q) {
    if (a == q) return 1;
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32* a, int32* q) {
    ensures result == 0 or result == 1;
} by {
    branch {
        true => { step_until(function.exit); close(); }
        false => { step_until(function.exit); close(); }
    }
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
