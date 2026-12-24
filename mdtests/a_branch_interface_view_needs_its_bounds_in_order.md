# A branch interface's view needs its bounds in order

Whoever holds `views p[a..b]` may use `a <= b`. Both bounds lie inside the held
range here, but nothing puts them in order, so the arms cannot hand it on.
`in_order(p, 3, 1, 0)` returns 0.

```c filename=order.c
int in_order(int *p, int a, int b, int x) {
    if (x > 0) {
        x = 1;
    } else {
        x = 2;
    }
    return a <= b;
}
```

```click
verifying "order.c";

int32 in_order(int32 *p, int32 a, int32 b, int32 x) {
    views p[0..4];
    requires 0 <= a and a <= 4 and 0 <= b and b <= 4;
    ensures result == 1;
} by {
    branch ensuring { views p[a..b]; } {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `branch ensuring` did not establish resource fact
```
