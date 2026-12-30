# the unwritten part of a rejoined array is not lent

The call leaves `d[5]` unwritten and gives it back beside `a[0..5]`. The two
are one array again, and its last element is still unwritten.

```c filename=the_unwritten_part_of_a_rejoined_array_is_not_lent.c
void refill(int *c, int n);
void lend(int *c);

int onto_it(int *a, int *d, int i) {
    refill(a + 5, 1);
    lend(a + i);
    return 0;
}
```

```click
verifying "the_unwritten_part_of_a_rejoined_array_is_not_lent.c";

extern void refill(int32* c, int32 n) {
    requires 0 <= n;
    consumes c[0..n];
    produces uninitialized(c[0..n]);
}
extern void lend(int32* c) { owns c[0..2]; }

int32 onto_it(int32* a, int32* d, int32 i) {
    requires d == a;
    requires i == 4;
    consumes a[0..5];
    consumes d[5..6];
}
```

```expect
fail: holds its range as initialized
```
