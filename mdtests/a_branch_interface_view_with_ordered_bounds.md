# A branch interface hands on a view with ordered bounds

The bounds are in order in each arm, so the view is established and its order
is known after the branch.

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
    requires 0 <= a and a <= b and b <= 4;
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
pass
```
