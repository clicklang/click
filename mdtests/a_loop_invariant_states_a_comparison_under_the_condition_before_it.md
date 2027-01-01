# A loop invariant states a comparison under the condition before it

`p == q` runs only when `k > 0`, so the invariant has to say that `p` and `q` can be
compared only then.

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
    requires k > 0 implies (p == q or address(p) != address(q));
    ensures result == 0;
} by {
    loop {
        decreases k;
        invariant k > 0 implies (p == q or address(p) != address(q));
        initialize by close();
        maintain by { step(); close(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
