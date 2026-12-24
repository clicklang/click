# A branch interface may not view a cell the function still owns

`p` ends up at `r` or `s`, and the function owns both cells throughout. A view
of `*p` kept beside those owners would let `*p == 0` survive the store to `*r`:
`f(&x, &y, 1)` returns 1. The joined name does not say which owner to give up,
so the interface cannot export the view.

```c filename=a_branch_interface_may_not_view_a_cell_the_function_still_owns.c
int f(int *r, int *s, int a)
{
    int *p;
    if (a) {
        p = r;
    } else {
        p = s;
    }
    *r = 1;
    return *p;
}
```

```click
verifying "a_branch_interface_may_not_view_a_cell_the_function_still_owns.c";

int32 f(int32* r, int32* s, int32 a) {
    owns *r;
    owns *s;
    requires *r == 0;
    requires *s == 0;
    ensures result == 0;
} by {
    step();
    branch ensuring { views *p; fact *p == 0; } {
        true => { step(); }
        false => { step(); }
    }
    step();
    have *p == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: an interface `views` clause names memory whose owner the interface does not export
```
