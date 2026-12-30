# An empty piece does not hide the one beside it

The first piece `two` gives back, `a[i..i]`, is empty. The place `a[i]` is in the
second one, which starts at the same address.

```c filename=an_empty_piece_does_not_hide_the_one_beside_it.c
void two(int *p, int l, int m, int h);

int read(int *a, int i) {
    two(a, i, i, 5);
    return a[i];
}
int write(int *a, int *d, int i) {
    two(d, i + 1, i + 1, 5);
    a[i + 1] = 3;
    return a[i + 1];
}
int after(int *a, int i) {
    two(a, 0, i, i);
    return a[i];
}
int again(int *a, int *d, int i) {
    two(d, i, i, i + 1);
    two(a, i + 1, i + 1, i + 2);
    return a[i];
}
```

```click
verifying "an_empty_piece_does_not_hide_the_one_beside_it.c";

extern void two(int32* p, int32 l, int32 m, int32 h) {
    requires l <= m and m <= h;
    consumes p[l..h];
    produces p[l..m];
    produces p[m..h];
}

int32 read(int32* a, int32 i) {
    requires 0 <= i and i <= 2;
    consumes a[0..8];
}
int32 write(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 0 <= i and i <= 2;
    consumes a[0..8];
    ensures result == 3;
}
int32 after(int32* a, int32 i) {
    requires 0 <= i and i <= 2;
    consumes a[0..8];
}
int32 again(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 0 <= i and i <= 2;
    consumes a[0..8];
}
```

```expect
pass
```
