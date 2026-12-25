# A lent resource that keeps its fields but moves keeps no earlier value

Unchanged bounds do not mean an unchanged place: `give` moved the pointer the
range starts at. The value `y` had before `hide` must not survive.

```c filename=a_lent_resource_that_keeps_its_fields_but_moves_keeps_no_earlier_value.c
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
verifying "a_lent_resource_that_keeps_its_fields_but_moves_keeps_no_earlier_value.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
extern void give(struct s* a, int32* y) {
    consumes stash();
    owns r: box(a);
    ensures r.lo == old(r.lo);
    ensures r.hi == old(r.hi);
    ensures a->d == y;
    ensures *y == 9;
}
int32 f(int32* x) { consumes *x; ensures result == 2; } by {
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
fail: result == 2
```
