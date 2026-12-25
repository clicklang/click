# A call reads cells written through an equal pointer

A cell written under one name is written under every equal name, also when
the names differ by an offset or each writes part of the range.

```c filename=alias.c
int32 second(int32 *p) { return p[1]; }
int32 chain(int32 *p, int32 *q, int32 *r) { p[0] = 1; p[1] = 2; return second(r); }
int32 halves(int32 *p, int32 *q) { p[0] = 1; q[1] = 2; return second(q); }
int32 shifted(int32 *p, int32 *q) { p[1] = 1; p[2] = 2; return second(q); }
```

```click
verifying "alias.c";

int32 second(int32* p) {
    views p[0..2];
    ensures result == p[1];
}
int32 chain(int32* p, int32* q, int32* r) {
    requires p == q;
    requires q == r;
    owns uninitialized(p[0..2]);
    ensures result == 2;
}
int32 halves(int32* p, int32* q) {
    requires p == q;
    owns uninitialized(p[0..2]);
    ensures result == 2;
}
int32 shifted(int32* p, int32* q) {
    requires q == p + 1;
    owns uninitialized(p[0..4]);
    ensures result == 2;
}
```

```expect
pass
```
