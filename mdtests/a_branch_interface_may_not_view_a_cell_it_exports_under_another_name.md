# A branch interface may not view a cell it exports under another name

In the first arm `q` points to the cell `p` names, so `views *p; owns *q;` would
take both from one owner. `f(&x, &y, 1)` returns 1.

```c filename=a_branch_interface_may_not_view_a_cell_it_exports_under_another_name.c
int f(int *p, int *r, int a)
{
    int *q;
    if (a) {
        q = p;
    } else {
        q = r;
    }
    *q = 1;
    return *p;
}
```

```click
verifying "a_branch_interface_may_not_view_a_cell_it_exports_under_another_name.c";

int32 f(int32* p, int32* r, int32 a) {
    consumes *p;
    consumes *r;
    requires *p == 0;
    ensures result == 0;
} by {
    step();
    branch ensuring { views *p; owns *q; fact *p == 0; } {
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
