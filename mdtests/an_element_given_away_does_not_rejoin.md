# an element given away does not rejoin

`keep` consumes `a[i]` and returns nothing, so the array stays in two pieces
around a gap. A later call on `a + j` takes the second piece apart and joins it
again, and must not close the gap.

```c filename=an_element_given_away_does_not_rejoin.c
void keep(int *cell);
int get(const int *cell);

void caller(int *a, int i, int j, int n) {
    keep(a + i);
    get(a + j);
    get(a + j);
    get(a + i);
}
```

```click
verifying "an_element_given_away_does_not_rejoin.c";

extern void keep(int32 *cell) { consumes cell[0..1]; }
extern int32 get(const int32 *cell) { views cell[0..1]; }

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires i < j;
    requires j < n;
    consumes a[0..n];
}
```

```expect
fail: cannot supply `views a[i]` at this call.
```
