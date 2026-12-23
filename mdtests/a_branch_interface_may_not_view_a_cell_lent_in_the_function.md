# A branch interface may not view a cell lent in the function

The function lends `*r` and `*s`, and could end either loan after the join. The
view of `*p` would outlive the loan it reads through: `f(&x, &y, 1)` returns 1.

```c filename=a_branch_interface_may_not_view_a_cell_lent_in_the_function.c
void lend(int *p);
void drop(int *p);

int f(int *r, int *s, int a)
{
    int *p;
    lend(r);
    lend(s);
    if (a) {
        p = r;
    } else {
        p = s;
    }
    drop(r);
    drop(s);
    *r = 1;
    return *p;
}
```

```click
resource cursor(p: int32*) {
    views *p;
}

verifying "a_branch_interface_may_not_view_a_cell_lent_in_the_function.c";

extern void lend(int32* p) {
    views *p as input;
    produces view(*p) from input;
    ensures *p == old(*p);
}

extern void drop(int32* p) {
    consumes cursor(p);
}

int32 f(int32* r, int32* s, int32 a) {
    owns *r;
    owns *s;
    requires *r == 0;
    requires *s == 0;
    ensures result == 0;
} by {
    step();
    step();
    step();
    branch ensuring { views *p; fact *p == 0; } {
        true => { step(); }
        false => { step(); }
    }
    fold(cursor(r));
    step();
    fold(cursor(s));
    step();
    step();
    have *p == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: an interface `views` clause names memory whose owner the interface does not export
```
