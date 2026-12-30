# a store two constant steps away changes the cell

`d` is three elements into `a`, stated one element at a time, so the store to
`d[0]` changes `a[3]`.

```c filename=a_store_two_constant_steps_away_changes_the_cell.c
int last(int *a, int *e, int *q, int *d) {
    a[3] = 7;
    d[0] = 9;
    return a[3];
}
```

```click
verifying "a_store_two_constant_steps_away_changes_the_cell.c";

int32 last(int32* a, int32* e, int32* q, int32* d) {
    requires e == a + 1;
    requires q == e + 1;
    requires d == q + 1;
    owns a[0..6];
    ensures result == 7;
}
```

```expect
fail: result == 7
```
