# A call reads no unwritten cell in a range whose end exceeds int32

`a + m` is past the largest `int32`. Its 32-bit sum is negative, which placed the
end of the range `at` views before the unwritten cell `at` reads.

```c filename=wrap.c
int32 at(uint8 *p, int32 i, int32 m) { return p[i]; }
int32 middle(uint8 *q, int32 a, int32 m) { return at(q + a, 5, m); }
```

```click
verifying "wrap.c";

int32 at(uint8* p, int32 i, int32 m) {
    requires 0 <= i and i < m;
    views p[0..m];
    ensures result == (p[i] as int32);
}
int32 middle(uint8* q, int32 a, int32 m) {
    requires a == 2147483000 and m == 1000;
    owns (q + a)[0..5];
    owns uninitialized((q + a)[5..6]);
    owns (q + a)[6..m];
    ensures result == result;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
