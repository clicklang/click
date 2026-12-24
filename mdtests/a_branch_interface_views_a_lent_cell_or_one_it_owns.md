# A branch interface views a lent cell or one it owns

`pick` selects between two cells its caller lent, and nothing it owns can write
them. `put` exports the selected cell and a view of it, which reads through that
owner and ends with it.

```c filename=a_branch_interface_views_a_lent_cell_or_one_it_owns.c
int pick(int *r, int *s, int a)
{
    int *p;
    if (a) {
        p = r;
    } else {
        p = s;
    }
    return *p;
}

int put(int *r, int *s, int a)
{
    int *p;
    if (a) {
        p = r;
    } else {
        p = s;
    }
    *p = 1;
    return *p;
}
```

```click
verifying "a_branch_interface_views_a_lent_cell_or_one_it_owns.c";

int32 pick(int32* r, int32* s, int32 a) {
    views *r;
    views *s;
    requires *r == 0;
    requires *s == 0;
    ensures result == 0;
} by {
    step();
    branch ensuring { views *p; fact *p == 0; } {
        true => { step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}

int32 put(int32* r, int32* s, int32 a) {
    consumes *r;
    consumes *s;
    ensures result == 1;
} by {
    step();
    branch ensuring { views *p; owns *p; } {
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
