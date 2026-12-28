# A struct copy at a truncated index before the array is refused

`(short)65535` is -1, so the elements reached start before the array.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int f(long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + (short)i) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(int64 i) { requires 65535 <= i and i <= 65539; ensures result == 1; }
```

```expect
fail: is writable (8 bytes)
```
