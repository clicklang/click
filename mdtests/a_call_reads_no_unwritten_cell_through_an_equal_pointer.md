# A call reads no unwritten cell through an equal pointer

`r` equals `p` through `q`, and only `p[0]` is written, so `second(r)` would
read an unwritten cell.

```c filename=alias.c
int32 second(int32 *p) { return p[1]; }
int32 mid(int32 *p, int32 *q, int32 *r) { p[0] = 1; return second(r); }
```

```click
verifying "alias.c";

int32 second(int32* p) {
    views p[0..2];
    ensures result == p[1];
}
int32 mid(int32* p, int32* q, int32* r) {
    requires p == q;
    requires q == r;
    owns uninitialized(p[0..2]);
    ensures result == result;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
