# A call reads a written range at an offset

The end of the range `written` passes exceeds the largest `int32`, and every cell
of it is written. In `prefix` the range ends at the unwritten cells.

```c filename=wrap.c
int32 at(uint8 *p, int32 i, int32 m) { return p[i]; }
int32 written(uint8 *q, int32 a, int32 m) { return at(q + a, 5, m); }
int32 prefix(uint8 *p, int32 i, int32 n, int32 m) { return at(p + i, 0, n - i); }
```

```click
verifying "wrap.c";

int32 at(uint8* p, int32 i, int32 m) {
    requires 0 <= i and i < m;
    views p[0..m];
    ensures result == (p[i] as int32);
}
int32 written(uint8* q, int32 a, int32 m) {
    requires a == 2147483000 and m == 1000;
    owns (q + a)[0..m];
    ensures result == result;
}
int32 prefix(uint8* p, int32 i, int32 n, int32 m) {
    requires 0 <= i and i < n and n < m and m < 1000;
    owns p[0..n];
    owns uninitialized(p[n..m]);
    ensures result == (p[i] as int32);
}
```

```expect
pass
```
