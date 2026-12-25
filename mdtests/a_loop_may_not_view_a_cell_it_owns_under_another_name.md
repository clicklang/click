# A loop may not view a cell it owns under another name

`f` owns one cell, and `p` and `q` both point to it. The loop declares `views
*p;` and `owns *q;`, so its body could write the cell it also holds a stable
view of, and `*p == 0` would survive the store to `*q`. `f(&x, &x, 1)` returns
1. The function has nothing left to lend the view from once the loop owns the
cell.

```c filename=a_loop_may_not_view_a_cell_it_owns_under_another_name.c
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
verifying "a_loop_may_not_view_a_cell_it_owns_under_another_name.c";

int32 f(int32* p, int32* q, int32 n) {
    requires 0 <= n;
    requires p == q;
    owns *p;
    requires *p == 0;
    ensures result == 0;
} by {
    step();
    step();
    loop {
        views *p;
        owns *q;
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
