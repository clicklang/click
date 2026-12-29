# a call that leaves a piece unwritten keeps the rest

`refill` and `clear` give their range back without its values. The values
beside the range stay known under each name of the array, and another array
stays initialized, though the call named its range through an equal pointer.

```c filename=a_call_that_leaves_a_piece_unwritten_keeps_the_rest.c
void refill(int *c, int l, int h);
void clear(int *c);
void set(int *c, int v);
void peek(int *c, int l, int h);

int another_array(int *a, int *d, int *x, int i, int n) {
    refill(d, 0, i);
    peek(x, i, n);
    return x[i] == 3;
}

int another_array_after_the_end(int *a, int *d, int *x, int i, int n) {
    refill(d, i, n);
    return x[i] == 3;
}

int stored_beside(int *a, int *d) {
    d[2] = 82;
    clear(a + 1);
    return a[2];
}

int set_beside(int *a) {
    set(a + 2, 82);
    clear(a + 1);
    a[1] = 7;
    return a[1] + a[2];
}
```

```click
verifying "a_call_that_leaves_a_piece_unwritten_keeps_the_rest.c";

extern void refill(int32* c, int32 l, int32 h) {
    requires 0 <= l and l <= h;
    consumes c[l..h];
    produces uninitialized(c[l..h]);
}
extern void clear(int32* c) {
    consumes c[0..1];
    produces uninitialized(c[0..1]);
}
extern void set(int32* c, int32 v) {
    owns c[0..1];
    ensures c[0] == v;
}
extern void peek(int32* c, int32 l, int32 h) {
    requires 0 <= l and l <= h;
    views c[l..h];
}

int32 another_array(int32* a, int32* d, int32* x, int32 i, int32 n) {
    requires d == a;
    requires 0 <= i and i < n and n <= 2000;
    consumes a[0..n];
    consumes x[0..n];
}
int32 another_array_after_the_end(int32* a, int32* d, int32* x, int32 i, int32 n) {
    requires d == a;
    requires 0 <= i and i < n and n <= 2000;
    consumes a[0..n];
    consumes x[0..n];
}
int32 stored_beside(int32* a, int32* d) {
    requires d == a;
    consumes a[1..4];
    ensures result == 82;
}
int32 set_beside(int32* a) {
    consumes a[1..4];
    ensures result == 89;
}
```

```expect
pass
```
