# Calls through two names leave one array

Each function holds one array and has a second pointer into it. Calls take
pieces through one name and give them back, and the rest of the array is still
used through the other.

```c filename=t.c
void set(int *cells, int count);
void drop(int *cells, int count);
void ends(int *cells);
void split(int *cells, int count, int at);
void drop_first(int *cells, int count);

int read_after_both_ends(int *a, int *d) {
    ends(d);
    return d[2] == 3;
}

int read_past_a_cell_lent_by_the_other_name(int *a, int *d) {
    set(d + 4, 1);
    return d[2] == 3;
}

int read_beside_a_cell_kept_by_the_call(int *a, int *d) {
    drop(d + 1, 1);
    return d[3] == 3;
}

int read_at_an_offset(int *a, int *e) {
    ends(a);
    return e[1] == 3;
}

void lend_across_an_offset(int *a, int *d) {
    set(d + 2, 2);
    set(a + 3, 1);
}

void take_from_the_piece_of_the_other_name(int *a, int *d) {
    set(a + 3, 1);
}

int *one_past_the_end(int *a, int *d) {
    set(d + 4, 1);
    return d + 5;
}

int store_beside_a_cell_of_the_other_name(int *d, int *e) {
    set(e, 3);
    e[1] = 9;
    return d[1];
}

int read_a_piece_that_ends_at_a_constant(int *a, int *d, int i) {
    split(d, 3, i);
    return a[3] == 3;
}

int read_a_piece_that_starts_at_a_constant(int *a, int *e, int n) {
    drop_first(e, 3);
    return e[2] == 3;
}
```

```click
verifying "t.c";

extern void set(int32* cells, int32 count) {
    requires 0 <= count;
    owns cells[0..count];
}

extern void drop(int32* cells, int32 count) {
    requires 0 <= count;
    consumes cells[0..count];
}

extern void ends(int32* cells) {
    consumes cells[0..3];
    produces cells[0..1];
    produces cells[2..3];
}

extern void split(int32* cells, int32 count, int32 at) {
    requires 0 <= at and at <= count;
    consumes cells[0..count];
    produces cells[0..at];
    produces cells[at..count];
}

extern void drop_first(int32* cells, int32 count) {
    requires 1 <= count;
    consumes cells[0..count];
    produces cells[1..count];
}

int32 read_after_both_ends(int32* a, int32* d) {
    requires d == a;
    consumes a[0..5];
}

int32 read_past_a_cell_lent_by_the_other_name(int32* a, int32* d) {
    requires d == a;
    consumes a[0..5];
}

int32 read_beside_a_cell_kept_by_the_call(int32* a, int32* d) {
    requires d == a;
    consumes a[0..5];
}

int32 read_at_an_offset(int32* a, int32* e) {
    requires e == a + 1;
    consumes a[0..5];
}

void lend_across_an_offset(int32* a, int32* d) {
    requires d == a + 1;
    owns a[1..5];
}

void take_from_the_piece_of_the_other_name(int32* a, int32* d) {
    requires d == a;
    consumes a[0..2];
    consumes d[3..6];
}

int32* one_past_the_end(int32* a, int32* d) {
    requires d == a;
    owns a[0..5];
    ensures result == a + 5;
}

int32 store_beside_a_cell_of_the_other_name(int32* d, int32* e) {
    requires e == d + 2;
    consumes d[0..5];
    requires d[1] == 11;
    ensures result == 11;
}

int32 read_a_piece_that_ends_at_a_constant(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 0 <= i and i <= 1;
    consumes a[0..5];
}

int32 read_a_piece_that_starts_at_a_constant(int32* a, int32* e, int32 n) {
    requires e == a + 2;
    requires 5 <= n;
    consumes a[0..n];
}
```

```expect
pass
```
