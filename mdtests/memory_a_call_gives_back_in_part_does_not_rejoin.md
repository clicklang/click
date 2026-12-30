# memory a call gives back in part does not rejoin

`refill` consumes `count` cells and produces all but the last of them, so the
array keeps a gap and cannot be passed whole.

```c filename=memory_a_call_gives_back_in_part_does_not_rejoin.c
void refill(unsigned char *cells, int count);
void use(unsigned char *cells, int count);

void caller(unsigned char *a, int i, int n) {
    refill(a + i, 2);
    use(a, n);
}
```

```click
verifying "memory_a_call_gives_back_in_part_does_not_rejoin.c";

extern void refill(uint8 *cells, int32 count) {
    requires 0 <= count;
    consumes cells[0..count];
    requires 1 <= count;
    produces uninitialized(cells[0..count - 1]);
}
extern void use(uint8 *cells, int32 count) {
    requires 0 <= count;
    owns uninitialized(cells[0..count]);
}

void caller(uint8 *a, int32 i, int32 n) {
    requires 0 <= i and i <= 100;
    requires 200 <= n;
    consumes a[0..n];
}
```

```expect
fail: missing resource fact `owns a[0..n]`
```
