# a cell beside lost ones is read through an equal pointer

`lose` hands `a[3]` and `a[4]` back unwritten. `d[1]` is `a[2]`, which the caller
kept, whether it holds one array or one split at an index.

```c filename=a_cell_beside_lost_ones_is_read_through_an_equal_pointer.c
void lose(int *z);

int whole(int *a, int *d, int n) {
    lose(a + 3);
    lose(a + 4);
    return d[1];
}

int split(int *a, int *d, int i) {
    lose(a + 2);
    return d[3];
}
```

```click
verifying "a_cell_beside_lost_ones_is_read_through_an_equal_pointer.c";

extern void lose(int32* z) {
    consumes uninitialized(z[0..1]);
    produces uninitialized(z[0..1]);
}

int32 whole(int32* a, int32* d, int32 n) {
    requires d == a + 1;
    requires 5 <= n and n <= 6;
    consumes a[0..n];
    requires a[2] == 12;
    ensures result == 12;
}

int32 split(int32* a, int32* d, int32 i) {
    requires d == a + 1;
    requires 0 <= i and i <= 2;
    consumes a[0..i];
    consumes a[i..6];
    requires a[4] == 14;
    ensures result == 14;
}
```

```expect
pass
```
