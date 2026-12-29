# A struct copy at a shifted index verifies

The bytes a copy reaches are the sum of every index and constant step in its
address, so a step by whole elements or a second index moves the bound.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int before(unsigned i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i - 1) = s;
    return b;
}
int after(unsigned long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i + 1) = s;
    return b;
}
int middle(long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    struct pair *p = a + 1;
    *(p + i) = s;
    return b;
}
int sum(unsigned i, unsigned j) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i + j) = s;
    return b;
}
int difference(long i, long j) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i - j) = s;
    return b;
}
int narrow(unsigned char i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i) = s;
    return b;
}
int truncated(long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + (short)i) = s;
    return b;
}
int masked(int i, unsigned char j) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + 1 + (i & 1)) = s;
    *(a + (signed char)j) = s;
    return b;
}
int nested(long i, long j) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    struct box m[2];
    *(m[i].v + j) = s;
    return b;
}
int shift(void) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *a = s;
    *(a + 1) = s;
    *(a + 2) = s;
    *(a + 3) = s;
    unsigned long i;
    for (i = 0; i < 3; i++) { *(a + i) = *(a + i + 1); }
    return b;
}
```

```click
verifying "a.c";
int32 before(uint32 i) { requires 1 <= i and i <= 4; ensures result == 1; }
int32 after(uint64 i) { requires i <= 2; ensures result == 1; }
int32 middle(int64 i) { requires -1 <= i and i <= 2; ensures result == 1; }
int32 sum(uint32 i, uint32 j) { requires i <= 1 and j <= 2; ensures result == 1; }
int32 difference(int64 i, int64 j) {
    requires 0 <= j and j <= i and i <= 3;
    ensures result == 1;
}
int32 narrow(uint8 i) { requires i <= 3; ensures result == 1; }
int32 truncated(int64 i) { requires 65536 <= i and i <= 65539; ensures result == 1; }
int32 masked(int32 i, uint8 j) { requires j <= 3; ensures result == 1; }
int32 nested(int64 i, int64 j) {
    requires 0 <= i and i <= 1;
    requires 0 <= j and j <= 2;
    ensures result == 1;
}
int32 shift() { ensures result == 1; } by {
    step_until(loop(0).entry);
    loop { decreases 3 - i; invariant i <= 3; invariant b == 1; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
