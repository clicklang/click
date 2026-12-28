# A fold may not view a cell its body owns

`f` owns one cell, and `p` and `q` both point to it. `pair(p, q)` views the one
and owns the other, so folding it needs a view the owned cell cannot also
supply. `store` relies on the two being apart: `f(&x, &x)` returns 1.

```c filename=a_fold_may_not_view_a_cell_its_body_owns.c
int store(int *p, int *q)
{
    *q = 1;
    return *p;
}

int f(int *p, int *q)
{
    return store(p, q);
}
```

```click
resource pair(p: int32*, q: int32*) {
    views *p;
    owns *q;
}

verifying "a_fold_may_not_view_a_cell_its_body_owns.c";

int32 store(int32* p, int32* q) {
    consumes pair(p, q);
    requires viewable(p[0..1]);
    requires *p == 0;
    ensures result == 0;
} by {
    unfold(pair(p, q));
    step();
    have *p == 0 by close();
    step_until(function.exit);
    close();
}

int32 f(int32* p, int32* q) {
    requires p == q;
    consumes *p;
    requires *p == 0;
    ensures result == 0;
} by {
    fold(pair(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: `fold(pair(p, q))` body views memory no borrow holds
```
