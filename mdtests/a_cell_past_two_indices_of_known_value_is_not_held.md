# a cell past two indices of known value is not held

`x[k]` is `y[2]`, one element past what `y` holds.

```c filename=a_cell_past_two_indices_of_known_value_is_not_held.c
int f(int *p, int *x, int *y, int j, int k) {
    return x[k];
}
```

```click
verifying "a_cell_past_two_indices_of_known_value_is_not_held.c";

int32 f(int32* p, int32* x, int32* y, int32 j, int32 k) {
    requires x == p + j and j == 1;
    requires y == p and k == 1;
    owns p[0..1];
    views y[1..2];
}
```

```expect
fail: missing resource fact `views x[k]`
```
