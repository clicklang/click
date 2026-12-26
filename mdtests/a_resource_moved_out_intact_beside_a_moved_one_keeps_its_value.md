# A resource moved out intact beside a moved one keeps its value

`give` hands `z` back with `moves_out`, which promises that its contents are unchanged.
Forgetting `y`, which `give` hands back at a place it chose, leaves that value alone.

```c filename=a_resource_moved_out_intact_beside_a_moved_one_keeps_its_value.c
void hide(int *y, int *z);
void give(int **p, int *y, int *z);
int f(int *x) {
    int y = 2;
    int z = 3;
    int *p = x;
    hide(&y, &z);
    give(&p, &y, &z);
    return z;
}
```

```click
abstract resource stash();
resource box(q: int32*) { owns *q; }

verifying "a_resource_moved_out_intact_beside_a_moved_one_keeps_its_value.c";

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
    ensures result == 3;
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
pass
```
