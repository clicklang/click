# a rejoined array does not grow

The array is whole again after the call on `a + i`, and no larger than before.
`j` may be `n`, one element past it, so the second call is refused.

```c filename=a_rejoined_array_does_not_grow.c
void put(int *cell);

void caller(int *a, int i, int j, int n) {
    put(a + i);
    put(a + j);
}
```

```click
verifying "a_rejoined_array_does_not_grow.c";

extern void put(int32 *cell) { owns cell[0..1]; }

void caller(int32 *a, int32 i, int32 j, int32 n) {
    requires 0 <= i;
    requires i < n;
    requires 0 <= j;
    requires j <= n;
    owns a[0..n];
}
```

```expect
fail: missing resource fact `owns a[j]`
```
