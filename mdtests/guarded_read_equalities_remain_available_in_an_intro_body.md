# An implication proof can use guarded read equalities implicitly

A call's guarantee is still usable under its range guard when the proof uses
the opposite equality orientation or needs two guarantees in sequence.

```c filename=preserved_cell.c
void keep(int* v, int n, int i) {}

void caller(int* v, int n, int i) {
    keep(v, n, i);
    keep(v, n, i);
}
```

```click
verifying "preserved_cell.c";

void keep(int32* v, int32 n, int32 i) {
    requires 0 <= n;
    owns v[0..n];
    ensures 0 <= i and i < n implies v[i] == old(v[i]);
}

void caller(int32* v, int32 n, int32 i) {
    requires 0 <= n;
    owns v[0..n];
} by {
    mark start;
    step();
    mark middle;
    step();
    have 0 <= i and i < n implies at(middle, v[i]) == v[i] by {
        intro() { close(); }
    }
    have 0 <= i and i < n implies v[i] == at(start, v[i]) by {
        intro() { close(); }
    }
    step();
    close();
}
```

```expect
pass
```
