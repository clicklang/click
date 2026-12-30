# a variable index is found in the piece that holds it

The facts bound the index, so they say which of several pieces of the array
the place is in. It need not be a constant.

```c filename=a_variable_index_is_found_in_the_piece_that_holds_it.c
void lend(int *c);
void tail(int *c);
void touch(int *c, int n);
void refill(int *c, int n);

int after_a_part_was_lost(int *a, int i) {
    tail(a + 4);
    lend(a + i);
    return 0;
}

int stored(int *a, int i) {
    a[i] = 3;
    return a[i] == 3;
}

int a_constant_place_beside_a_variable_one(int *a, int i) {
    refill(a + 2, 1);
    tail(a + i);
    touch(a + 4, 1);
    return 0;
}

int a_variable_place_in_the_second_piece(int *a, int i) {
    tail(a + 2);
    touch(a + i, 1);
    return 0;
}
```

```click
verifying "a_variable_index_is_found_in_the_piece_that_holds_it.c";

extern void lend(int32* c) { owns c[0..2]; }
extern void tail(int32* c) { consumes c[0..2]; produces c[1..2]; }
extern void touch(int32* c, int32 n) { requires 0 <= n; owns uninitialized(c[0..n]); }
extern void refill(int32* c, int32 n) {
    requires 0 <= n;
    consumes c[0..n];
    produces uninitialized(c[0..n]);
}

int32 after_a_part_was_lost(int32* a, int32 i) {
    requires i == 2;
    consumes a[0..6];
}
int32 stored(int32* a, int32 i) {
    requires 1 <= i and i <= 3;
    owns a[0..4];
    owns a[5..6];
    ensures result == 1;
}
int32 a_constant_place_beside_a_variable_one(int32* a, int32 i) {
    requires i == 3;
    consumes a[0..5];
}
int32 a_variable_place_in_the_second_piece(int32* a, int32 i) {
    requires i == 4;
    consumes a[0..6];
}
```

```expect
pass
```
