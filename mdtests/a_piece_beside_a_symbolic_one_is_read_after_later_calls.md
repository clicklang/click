# a piece beside a symbolic one is read after later calls

After the first call the caller holds `a[0..2 + i]` beside `a[2 + i..n]`. The
read of `a[0]` finds the first, not the only one written from `a`. In `viewed`
the call that only reads names the array by its other pointer, and the array is
whole again after it.

```c filename=a_piece_beside_a_symbolic_one_is_read_after_later_calls.c
void bump(int *c, int count);
void peek(const int *c, int count);

int one_name(int *a, int i, int n) {
    bump(a + 2, i);
    bump(a + 1, 1);
    return a[0];
}

int two_names(int *a, int *d, int i, int n) {
    bump(a + 2, i);
    bump(d + 1, 1);
    return a[0];
}

void viewed(int *a, int *d, int i) {
    peek(d, 3);
    bump(d + i, 1);
    bump(d + 2, 2);
}
```

```click
verifying "a_piece_beside_a_symbolic_one_is_read_after_later_calls.c";

extern void bump(int32* c, int32 count) {
    requires 0 <= count;
    owns c[0..count];
}
extern void peek(const int32* c, int32 count) {
    requires 0 <= count;
    views c[0..count];
}

int32 one_name(int32* a, int32 i, int32 n) {
    requires 0 <= i and i <= 2 and 5 <= n;
    consumes a[0..n];
}
int32 two_names(int32* a, int32* d, int32 i, int32 n) {
    requires d == a;
    requires 0 <= i and i <= 2 and 5 <= n;
    consumes a[0..n];
}
void viewed(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 0 <= i and i <= 1;
    consumes a[0..8];
}
```

```expect
pass
```
