# A loop may view one cell and own another

The function owns both cells. The loop views `*p`, which it leaves to the
function, and owns `*q`, so the store to `*q` keeps `*p == 0`. The clauses may
come in either order.

```c filename=a_loop_may_view_one_cell_and_own_another.c
int f(int *p, int *q, int n)
{
    int i = 0;
    while (i < n) {
        *q = 1;
        i = i + 1;
    }
    return *p;
}

int g(int *p, int *q, int n)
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
verifying "a_loop_may_view_one_cell_and_own_another.c";

int32 f(int32* p, int32* q, int32 n) {
    requires 0 <= n;
    owns *p;
    owns *q;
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

int32 g(int32* p, int32* q, int32 n) {
    requires 0 <= n;
    owns *p;
    owns *q;
    requires *p == 0;
    ensures result == 0;
} by {
    step();
    step();
    loop {
        owns *q;
        views *p;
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
pass
```
