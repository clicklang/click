# A loop may not view a cell inside a range it owns

The loop owns two cells of the function's array through `q`, and views the first
of them through `p`. `f(a, a, 1)` returns 1 when `a[0]` was 0.

```c filename=a_loop_may_not_view_a_cell_inside_a_range_it_owns.c
int f(int *p, int *q, int n)
{
    int i = 0;
    while (i < n) {
        *q = 1;
        i = i + 1;
    }
    return *p;
}
```

```click
verifying "a_loop_may_not_view_a_cell_inside_a_range_it_owns.c";

int32 f(int32* p, int32* q, int32 n) {
    requires 0 <= n;
    requires p == q;
    owns p[0..4];
    requires *p == 0;
    ensures result == 0;
} by {
    step();
    step();
    loop {
        views *p;
        owns q[0..2];
        invariant 0 <= i and i <= n;
        invariant *p == 0;
        decreases n - i;
        maintain by {
            step();
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop declares a resource the enclosing function does not hold
```
