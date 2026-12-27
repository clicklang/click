# A resource moved in intact and produced at a moved place keeps no earlier value

`hide` leaves `y` alone, but `give` hands it back with `produces box(*p)`, at the place it
sets `*p` to. `give` may have written it, so its value 2 is gone.

```c filename=a_resource_moved_in_intact_and_produced_at_a_moved_place_keeps_no_earlier_value.c
void hide(int *y, int *z);
void give(int **p, int *y, int *z);
int f(int *x) {
    int y = 2;
    int z = 3;
    int *p = x;
    hide(&y, &z);
    give(&p, &y, &z);
    return y;
}
```

```click
abstract resource stash();
resource box(q: int32*) { owns *q; }

verifying "a_resource_moved_in_intact_and_produced_at_a_moved_place_keeps_no_earlier_value.c";

extern void hide(int32* y, int32* z) {
    moves_in box(y);
    moves_in box(z);
    produces stash();
}
extern void give(int32** p, int32* y, int32* z) {
    consumes stash();
    owns *p;
    produces box(*p);
    moves_out box(z);
    ensures *p == y;
}

int32 f(int32* x) {
    ensures result == 2;
} by {
    step_until(call(hide, 0).entry);
    fold(box(&y));
    fold(box(&z));
    step();
    step_until(call(give, 0).entry);
    step(give);
    unfold(box(&y));
    unfold(box(&z));
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
