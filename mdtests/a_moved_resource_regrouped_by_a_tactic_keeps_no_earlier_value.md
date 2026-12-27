# A moved resource regrouped by a tactic keeps no earlier value

`give` hands back memory at `y`, which `f` gave away earlier. Taking the
resource apart with a tactic must not bring back the value `y` had before.

```c filename=a_moved_resource_regrouped_by_a_tactic_keeps_no_earlier_value.c
void hide(int *y);
void give(int **p, int *y);
void back(int *y);
int f(void) {
    int x = 1, y = 2;
    int *p = &x;
    hide(&y);
    give(&p, &y);
    back(&y);
    return y;
}
```

```click
abstract resource stash();
resource box(q: int32*) { owns *q; }
resource wrap(p: int32**) { owns *p; owns *(*p); }
verifying "a_moved_resource_regrouped_by_a_tactic_keeps_no_earlier_value.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
tactic split(p: int32**) { consumes wrap(p); produces *p; produces box(*p); ensures *p == old(*p); ensures *(*p) == old(*(*p)); } by {
    unfold(wrap(p));
    fold(box(*p));
}
extern void give(int32** p, int32* y) { consumes stash(); consumes *p; produces wrap(p); ensures *p == y; ensures *y == 9; }
extern void back(int32* y) { consumes box(y); produces *y; ensures *y == old(*y); }
int32 f() {
    ensures result == 2;
} by {
    step_until(call(back, 0).entry);
    split(&p);
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
