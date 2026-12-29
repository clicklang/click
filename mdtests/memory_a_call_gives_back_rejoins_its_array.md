# memory a call gives back rejoins its array

`refill` consumes a piece of the array and produces it again without its
values. The caller then holds the whole array, at a constant index, at a
variable one, and through another name for the array.

```c filename=memory_a_call_gives_back_rejoins_its_array.c
void refill(unsigned char *cells, int count);
void use(unsigned char *cells, int count);

void at_constant(unsigned char *a, int n) {
    refill(a + 4, 1);
    use(a, 6);
}

void at_variable(unsigned char *a, int i, int n) {
    refill(a + i, 1);
    use(a, n);
}

void by_another_name(unsigned char *a, unsigned char *b, int n) {
    use(a + 3, 3);
    refill(b + 4, 1);
    use(b, 6);
}
```

```click
verifying "memory_a_call_gives_back_rejoins_its_array.c";

extern void refill(uint8 *cells, int32 count) {
    requires 0 <= count;
    consumes cells[0..count];
    produces uninitialized(cells[0..count]);
}
extern void use(uint8 *cells, int32 count) {
    requires 0 <= count;
    owns uninitialized(cells[0..count]);
}

void at_constant(uint8 *a, int32 n) {
    requires 6 <= n;
    consumes a[0..n];
}

void at_variable(uint8 *a, int32 i, int32 n) {
    requires 0 <= i and i < n;
    consumes a[0..n];
}

void by_another_name(uint8 *a, uint8 *b, int32 n) {
    requires b == a;
    requires 6 <= n;
    consumes a[0..n];
}
```

```expect
pass
```
