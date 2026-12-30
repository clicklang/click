# pieces a call gives back at variable indices are found again

A call that gives a range back in pieces, or in part, leaves edges at the
indices its contract names. What the caller held beside the range keeps its own
edge there, so an access at either index finds its piece.

```c filename=pieces_a_call_gives_back_at_variable_indices_are_found_again.c
void split(int *c, int l, int m, int h);
void half(int *c, int l, int m, int h);
void peek(int *c, int l, int h);
void mix(int *p, int *q, int *r);
void keep(int *c);

int at_the_end(int *a, int i, int j, int k, int n) {
    split(a, i, j, k);
    a[k] = 3;
    return a[k] == 3;
}

int at_the_start(int *a, int i, int j, int k, int n) {
    split(a, i, j, k);
    a[i] = 3;
    return a[i] == 3;
}

int lent_after(int *a, int i, int j, int k, int n) {
    split(a, 0, i, j);
    peek(a, j, k);
    return 0;
}

int partly_unwritten(int *a, int i, int j, int k, int n) {
    half(a, i, j, k);
    a[i] = 3;
    return a[i] == 3;
}

int lent_again(int *a, int *d, int i, int j, int k, int n) {
    mix(d + i, d + j, d + k);
    keep(a + i);
    return 0;
}
```

```click
verifying "pieces_a_call_gives_back_at_variable_indices_are_found_again.c";

extern void split(int32* c, int32 l, int32 m, int32 h) {
    requires 0 <= l and l <= m and m <= h;
    consumes c[l..h];
    produces c[l..m];
    produces c[m..h];
}
extern void half(int32* c, int32 l, int32 m, int32 h) {
    requires 0 <= l and l <= m and m <= h;
    consumes c[l..h];
    produces uninitialized(c[l..m]);
    produces c[m..h];
}
extern void peek(int32* c, int32 l, int32 h) {
    requires 0 <= l and l <= h;
    views c[l..h];
}
extern void mix(int32* p, int32* q, int32* r) {
    owns p[0..1];
    consumes q[0..1];
    consumes r[0..1];
    produces uninitialized(q[0..1]);
    produces uninitialized(r[0..1]);
}
extern void keep(int32* c) { owns c[0..1]; }

int32 at_the_end(int32* a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i and i < j and j < k and k < n and n <= 2000;
    consumes a[0..n];
    ensures result == 1;
}
int32 at_the_start(int32* a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i and i < j and j < k and k < n and n <= 2000;
    consumes a[0..n];
    ensures result == 1;
}
int32 lent_after(int32* a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i and i < j and j < k and k < n and n <= 2000;
    consumes a[0..n];
}
int32 partly_unwritten(int32* a, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i and i < j and j < k and k < n and n <= 2000;
    consumes a[0..n];
    ensures result == 1;
}
int32 lent_again(int32* a, int32* d, int32 i, int32 j, int32 k, int32 n) {
    requires 0 <= i and i < j and j < k and k < n and n <= 2000;
    requires d == a;
    consumes a[0..n];
}
```

```expect
pass
```
