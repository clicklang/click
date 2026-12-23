# A branch interface may not view through a resource the function gives away

`f` holds a read view of `*r` in `reader(r)` and trades it for ownership of the
cell, as upgrading a read lock does. A view of `*p` made at the join would
outlive that trade. With `p` at `r`, `f` returns 1.

```c filename=a_branch_interface_may_not_view_through_a_resource_the_function_gives_away.c
void upgrade(int *p);

int f(int *r, int *s, int a)
{
    int *p;
    if (a) {
        p = r;
    } else {
        p = s;
    }
    upgrade(r);
    *r = 1;
    return *p;
}
```

```click
resource reader(p: int32*) {
    views *p;
}

verifying "a_branch_interface_may_not_view_through_a_resource_the_function_gives_away.c";

extern void upgrade(int32* p) {
    consumes reader(p);
    produces *p;
    ensures *p == old(*p);
}

int32 f(int32* r, int32* s, int32 a) {
    consumes reader(r);
    owns reader(s);
    requires viewable(r[0..1]);
    requires viewable(s[0..1]);
    requires *r == 0;
    requires *s == 0;
    produces *r;
    ensures result == 0;
} by {
    unfold(reader(r));
    unfold(reader(s));
    step();
    branch ensuring { views *p; fact *p == 0; } {
        true => { step(); }
        false => { step(); }
    }
    fold(reader(s));
    fold(reader(r));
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
