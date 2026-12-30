# a cell past a split is held when its place has another name

The call takes `p[1]` as `x[i]` and leaves `p[(i + 2)..3]`. `p + k` is `y` too,
and the value of `k` still places it in what is left.

```c filename=a_cell_past_a_split_is_held_when_its_place_has_another_name.c
void fill(int *q);

int f(int *p, int *x, int *y, int i, int k) {
    fill(x + i);
    return p[k];
}
```

```click
verifying "a_cell_past_a_split_is_held_when_its_place_has_another_name.c";

extern void fill(int32* q) {
    owns q[0..1];
}

int32 f(int32* p, int32* x, int32* y, int32 i, int32 k) {
    requires y == p + k;
    requires x == p + 1;
    requires k == 2;
    requires i == 0;
    owns p[0..3];
}
```

```expect
pass
```
