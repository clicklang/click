# A loop may not return a resource longer than the cells it holds

`grow` owns one cell of `d` when `*n` is 1. Its loop stores 2 to `*n`, and the
resource then covers `d[1]` too, which the loop does not hold. `set` would write
`d[1]`, and `g` returns 7, not 5.

```c filename=a_loop_may_not_return_a_resource_longer_than_the_cells_it_holds.c
void grow(int *n, int *d) {
    int k = 0;
    while (k < 1) {
        *n = 2;
        k = k + 1;
    }
}
void set(int *n, int *d) {
    grow(n, d);
    if (*n == 2) d[1] = 7;
}
int g(int *a) {
    int n;
    n = 1;
    set(&n, a);
    return a[1];
}
```

```click
verifying "a_loop_may_not_return_a_resource_longer_than_the_cells_it_holds.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
void grow(int32* n, int32* d) { owns vec(n, d); } by {
    step(); step();
    loop { owns vec(n, d); invariant 0 <= k; invariant k <= 1; decreases 1 - k; }
    step(); close();
}
void set(int32* n, int32* d) {
    consumes vec(n, d);
    requires *n == 1;
    produces *n;
} by {
    step(); unfold(vec(n, d));
    branch { true => { step(); } false => {} }
    step(); close();
}
int32 g(int32* a) {
    consumes a[0..2];
    requires a[1] == 5;
    ensures result == 5;
} by {
    step(); step(); fold(vec(&n, a)); step(); step(); close();
}
```

```expect
fail: missing resource fact `owns vec(n, d)`
```
