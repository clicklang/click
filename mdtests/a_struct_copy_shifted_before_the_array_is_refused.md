# A struct copy shifted before the array is refused

Nothing keeps `i - 1` at or above zero.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int f(long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    struct pair *p = a + 1;
    *(p + i) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(int64 i) { requires -2 <= i and i <= 2; ensures result == 1; }
```

```expect
fail: is writable (8 bytes)
```
