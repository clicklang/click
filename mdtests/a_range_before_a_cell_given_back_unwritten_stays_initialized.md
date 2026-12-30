# a range before a cell given back unwritten stays initialized

`refill` gives `a[i]` back without a value, and `3 <= i`. The first three
cells are not it, so `sum` may still read them.

```c filename=a_range_before_a_cell_given_back_unwritten_stays_initialized.c
void refill(unsigned char *cells, int count);
int sum(const unsigned char *cells, int count);

int caller(unsigned char *a, int i, int n) {
    refill(a + i, 1);
    return sum(a, 3);
}
```

```click
verifying "a_range_before_a_cell_given_back_unwritten_stays_initialized.c";

extern void refill(uint8 *cells, int32 count) {
    requires 0 <= count;
    consumes cells[0..count];
    produces uninitialized(cells[0..count]);
}
extern int32 sum(const uint8 *cells, int32 count) {
    requires 0 <= count;
    views cells[0..count];
}

int32 caller(uint8 *a, int32 i, int32 n) {
    requires 3 <= i and i < n;
    requires n <= 1000;
    consumes a[0..n];
}
```

```expect
pass
```
