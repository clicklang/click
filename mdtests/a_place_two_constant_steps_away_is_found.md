# a place two constant steps away is found

`e` is a step from `a`, and `a` a step from `q`. The other fact about `a` hides
neither the array from `e` nor the piece the call takes. `both_ways` states one
step in both directions.

```c filename=a_place_two_constant_steps_away_is_found.c
void take(int *c);

int read(int *a, int *e, int *q) {
    int *before = e - 1;
    return e[1] + before[0];
}

int last(int *a, int *e, int *q, int *d) {
    a[3] = 7;
    d[1] = 9;
    return a[3];
}

int both_ways(int *a, int *e) {
    return e[1];
}

void beside_a_symbolic_cut(int *a, int *e, int *q, int i) {
    take(e + 5);
}
```

```click
verifying "a_place_two_constant_steps_away_is_found.c";

extern void take(int32* c) {
    consumes c[0..1];
}

int32 read(int32* a, int32* e, int32* q) {
    requires e == a + 2;
    requires a == q + 2;
    owns a[0..6];
    requires a[3] == 5 and a[1] == 4;
    ensures result == 9;
}
int32 last(int32* a, int32* e, int32* q, int32* d) {
    requires e == a + 1;
    requires q == e + 1;
    requires d == q + 1;
    owns a[0..6];
    ensures result == 7;
}
int32 both_ways(int32* a, int32* e) {
    requires a == e - 2;
    requires e == a + 2;
    owns a[0..6];
    ensures result == a[3];
}
void beside_a_symbolic_cut(int32* a, int32* e, int32* q, int32 i) {
    requires e == a + 1;
    requires a == q + 2;
    requires 5 <= i and i <= 6;
    consumes a[3..i];
    consumes e[(i - 1)..7];
}
```

```expect
pass
```
