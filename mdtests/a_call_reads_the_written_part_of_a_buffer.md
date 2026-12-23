# A call may read the written part of a partly written buffer

The unwritten cells lie past the end of the range each call views, by constant
offsets and by the order of symbolic bounds. Writing the last cell makes the
whole range initialized.

```c filename=written_part.c
int32 second(int32 *p) { return p[1]; }
int32 at(int32 *p, int32 i, int32 m) { return p[i]; }
int32 before(int32 *p) { return second(p); }
int32 prefix(int32 *p, int32 n, int32 m) { return at(p, 0, n); }
int32 filled(int32 *p) { p[1] = 5; return second(p); }
```

```click
verifying "written_part.c";

int32 second(int32* p) {
    views p[0..2];
    ensures result == p[1];
}
int32 at(int32* p, int32 i, int32 m) {
    requires 0 <= i and i < m;
    views p[0..m];
    ensures result == p[i];
}
int32 before(int32* p) {
    owns p[0..2];
    owns uninitialized(p[2..3]);
    ensures result == p[1];
}
int32 prefix(int32* p, int32 n, int32 m) {
    requires 0 < n and n < m and m < 1000;
    owns p[0..n];
    owns uninitialized(p[n..m]);
    ensures result == p[0];
}
int32 filled(int32* p) {
    owns p[0..1];
    consumes uninitialized(p[1..2]);
    produces p[1..2];
    ensures result == 5;
}
```

```expect
pass
```
