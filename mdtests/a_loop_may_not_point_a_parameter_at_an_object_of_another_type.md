# A loop may not point a parameter at an object of another type

`q` points to an `int` where the loop starts, and would come round pointing at a
`float`.

```c filename=t.c
int f(int *q, int n) {
    float a = 0;
    int i = 0;
    while (i < n) {
        q = (int *)(void *)&a;
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
int32 f(int32* q, int32 n) {
    views q[0..1];
    requires 0 <= n;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: back-edge object class: scalar(Float)
```
