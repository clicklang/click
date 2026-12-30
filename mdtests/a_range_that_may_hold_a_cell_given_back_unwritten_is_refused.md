# a range that may hold a cell given back unwritten is refused

`refill` gives `a[i]` back without a value, and `i` may be 2, so `sum` might
read it.

```c filename=a_range_that_may_hold_a_cell_given_back_unwritten_is_refused.c
void refill(unsigned char *cells, int count);
int sum(const unsigned char *cells, int count);

int caller(unsigned char *a, int i, int n) {
    refill(a + i, 1);
    return sum(a, 3);
}
```

```click
verifying "a_range_that_may_hold_a_cell_given_back_unwritten_is_refused.c";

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
    requires 2 <= i and i < n;
    requires n <= 1000;
    consumes a[0..n];
}
```

```expect
fail: holds its range as initialized
```
