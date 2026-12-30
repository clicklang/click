# a cell at two indices of known value is held

`x[k]` is `p[j + k]`, one element after `y[0]`, whether `y` is held whole or was
split by a call.

```c filename=a_cell_at_two_indices_of_known_value_is_held.c
void lose(int *z);

int split(int *p, int *x, int *y, int j, int k) {
    lose(y + k);
    return x[k];
}

int whole(int *p, int *x, int *y, int j, int k) {
    return x[k];
}
```

```click
verifying "a_cell_at_two_indices_of_known_value_is_held.c";

extern void lose(int32* z) {
    consumes z[0..1];
    produces uninitialized(z[0..1]);
}

int32 split(int32* p, int32* x, int32* y, int32 j, int32 k) {
    requires x == p + j and j == 1;
    requires y == p + k and k == 0;
    consumes y[0..1];
    consumes y[1..2];
    requires y[1] == 7;
    ensures result == 7;
}

int32 whole(int32* p, int32* x, int32* y, int32 j, int32 k) {
    requires x == p + j and j == 1;
    requires y == p + k and k == 0;
    views y[0..2];
}
```

```expect
pass
```
