# A moved resource regrouped by a tactic has the value the call gives

A tactic runs no code. It only regroups what the proof holds, so the value
`give` stated for `y` still stands after `split` takes the resource apart.

```c filename=a_moved_resource_regrouped_by_a_tactic_has_the_value_the_call_gives.c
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
verifying "a_moved_resource_regrouped_by_a_tactic_has_the_value_the_call_gives.c";

extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
tactic split(p: int32**) { consumes wrap(p); produces *p; produces box(*p); ensures *p == old(*p); ensures *(*p) == old(*(*p)); } by {
    unfold(wrap(p));
    fold(box(*p));
}
extern void give(int32** p, int32* y) { consumes stash(); consumes *p; produces wrap(p); ensures *p == y; ensures *y == 9; }
extern void back(int32* y) { consumes box(y); produces *y; ensures *y == old(*y); }
int32 f() {
    ensures result == 9;
} by {
    step_until(call(back, 0).entry);
    split(&p);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
