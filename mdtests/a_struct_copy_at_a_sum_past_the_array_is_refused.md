# A struct copy at a sum past the array is refused

Each index is an element, but their sum need not be.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int f(long i, long j) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i + j) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(int64 i, int64 j) {
    requires 0 <= i and i <= 2;
    requires 0 <= j and j <= 2;
    ensures result == 1;
}
```

```expect
fail: is writable (8 bytes)
```
