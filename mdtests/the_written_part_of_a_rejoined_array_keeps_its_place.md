# the written part of a rejoined array keeps its place

The call leaves `d[5]` unwritten and gives it back beside `a[0..5]`. The two
are one array again, of which the first five elements are written.

```c filename=the_written_part_of_a_rejoined_array_keeps_its_place.c
void refill(int *c, int n);
void lend(int *c);

int before_it(int *a, int *d, int i) {
    refill(a + 5, 1);
    lend(a + i);
    return 0;
}
```

```click
verifying "the_written_part_of_a_rejoined_array_keeps_its_place.c";

extern void refill(int32* c, int32 n) {
    requires 0 <= n;
    consumes c[0..n];
    produces uninitialized(c[0..n]);
}
extern void lend(int32* c) { owns c[0..2]; }

int32 before_it(int32* a, int32* d, int32 i) {
    requires d == a;
    requires i == 3;
    consumes a[0..5];
    consumes d[5..6];
}
```

```expect
pass
```
