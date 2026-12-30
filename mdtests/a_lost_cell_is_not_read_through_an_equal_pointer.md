# a lost cell is not read through an equal pointer

`lose` hands `a[3]` back unwritten, and `d[2]` is `a[3]`.

```c filename=a_lost_cell_is_not_read_through_an_equal_pointer.c
void lose(int *z);

int f(int *a, int *d, int n) {
    lose(a + 3);
    return d[2];
}
```

```click
verifying "a_lost_cell_is_not_read_through_an_equal_pointer.c";

extern void lose(int32* z) {
    consumes uninitialized(z[0..1]);
    produces uninitialized(z[0..1]);
}

int32 f(int32* a, int32* d, int32 n) {
    requires d == a + 1;
    requires 5 <= n and n <= 6;
    consumes a[0..n];
}
```

```expect
fail: read of uninitialized storage
```
