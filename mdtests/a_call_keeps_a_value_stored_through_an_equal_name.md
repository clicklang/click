# a call keeps a value stored through an equal name

`d` and `a` are the same array. The caller holds it as `a`, stores through `d`,
and a call then takes a different element. The stored value stays.

```c filename=a_call_keeps_a_value_stored_through_an_equal_name.c
void take(int *p);
void bump(int *p);

int before(int *a, int *d, int i) {
    d[i] = 29;
    take(a + i - 1);
    return d[i];
}

int twice(int *a, int *d, int i) {
    bump(d + i);
    d[i] = 29;
    bump(a + i - 1);
    return a[i];
}

int constant(int *a, int *d, int i) {
    d[2] = 29;
    bump(a + i);
    return d[2];
}
```

```click
verifying "a_call_keeps_a_value_stored_through_an_equal_name.c";

extern void take(int32* p) {
    consumes p[0..1];
    produces uninitialized(p[0..1]);
}

extern void bump(int32* p) {
    owns p[0..1];
}

int32 before(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 5 <= i and i <= 7;
    consumes a[0..8];
    ensures result == 29;
}

int32 twice(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 5 <= i and i <= 7;
    owns a[0..8];
    ensures result == 29;
}

int32 constant(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 5 <= i and i <= 7;
    owns a[0..8];
    ensures result == 29;
}
```

```expect
pass
```
