# A lent resource that keeps its fields but moves has the value the call gives

`give` says the bounds of `box` stay as they were, and that its pointer now
names `y`. The range it hands back is therefore at `y`, with the value `give`
states.

```c filename=a_lent_resource_that_keeps_its_fields_but_moves_has_the_value_the_call_gives.c
struct s { int *d; };
void hide(int *y);
void give(struct s *a, int *y);
int f(int *x) {
    int y = 2;
    struct s h;
    h.d = x;
    hide(&y);
    give(&h, &y);
    return y;
}
```

```click
abstract resource stash();
resource box(a: struct s*) {
    field lo: int32;
    field hi: int32;
    owns a->d;
    owns a->d[lo..hi];
    fact lo == 0;
    fact hi == 1;
}
verifying "a_lent_resource_that_keeps_its_fields_but_moves_has_the_value_the_call_gives.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
extern void give(struct s* a, int32* y) {
    consumes stash();
    owns r: box(a);
    ensures r.lo == old(r.lo);
    ensures r.hi == old(r.hi);
    ensures a->d == y;
    ensures *y == 9;
}
int32 f(int32* x) { consumes *x; ensures result == 9; } by {
    step_until(call(give, 0).entry);
    let b = fold(box(&h), { lo: 0, hi: 1 });
    step(give, { r: b });
    let { lo: l, hi: u } = unfold(b);
    have h.d == &y by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
