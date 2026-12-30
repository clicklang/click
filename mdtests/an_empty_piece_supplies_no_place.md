# an empty piece supplies no place

`first` takes `p[l..h]` and gives back `p[l..l]`, which holds nothing.

```c filename=an_empty_piece_supplies_no_place.c
void first(int *p, int l, int h);

int f(int *a, int i) {
    first(a, i, 5);
    return a[i];
}
```

```click
verifying "an_empty_piece_supplies_no_place.c";

extern void first(int32* p, int32 l, int32 h) {
    requires l <= h;
    consumes p[l..h];
    produces p[l..l];
}

int32 f(int32* a, int32 i) {
    requires 0 <= i and i <= 2;
    consumes a[0..8];
}
```

```expect
fail: missing resource fact `views a[i]`
```
