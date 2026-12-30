# a call given the cell of an equal name may change it

`d` and `a` are the same array, and `bump` takes two elements. The second one is
`d[i]`, so its value is not known afterwards.

```c filename=a_call_given_the_cell_of_an_equal_name_may_change_it.c
void bump(int *p);

int f(int *a, int *d, int i) {
    d[i] = 29;
    bump(a + i - 1);
    return d[i];
}
```

```click
verifying "a_call_given_the_cell_of_an_equal_name_may_change_it.c";

extern void bump(int32* p) {
    owns p[0..2];
}

int32 f(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 5 <= i and i <= 7;
    owns a[0..8];
    ensures result == 29;
}
```

```expect
fail: `ensures result == 29` failed
```
