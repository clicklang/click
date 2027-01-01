# A comparison is not shown by a fact under another condition

The invariant says that `p` and `q` can be compared when `k > 1`. The loop compares
them when `k` is 1 too.

```c filename=t.c
int f(int k, int *p, int *q) {
    while (k > 0 && p == q) {
        k = k - 1;
    }
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32 k, int32* p, int32* q) {
    requires k > 1 implies (p == q or address(p) != address(q));
    ensures result == 0;
} by {
    loop {
        decreases k;
        invariant k > 1 implies (p == q or address(p) != address(q));
        initialize by close();
        maintain by { step(); close(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
