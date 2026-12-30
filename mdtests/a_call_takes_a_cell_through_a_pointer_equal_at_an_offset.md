# A call takes a cell through a pointer equal at an offset

Each function owns its range under one name and gives a call a cell under
another, a constant distance away.

```c filename=t.c
void one(int *p);
void last(int *a, int *d) { one(d + 3); }
void middle(int *a, int *d) { one(d + 1); }
void before(int *a, int *d) { one(a + 3); }
```

```click
verifying "t.c";

extern void one(int32* p) {
    owns p[0..1];
}

void last(int32* a, int32* d) {
    requires d == a + 1;
    owns a[1..5];
}

void middle(int32* a, int32* d) {
    requires d == a + 1;
    consumes a[1..5];
}

void before(int32* a, int32* d) {
    requires a == d + 1;
    owns d[0..5];
}
```

```expect
pass
```
