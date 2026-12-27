# A struct copy shifted past the array is refused

`i` is an element, but the element after it need not be.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int f(unsigned long i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + i + 1) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(uint64 i) { requires i <= 3; ensures result == 1; }
```

```expect
fail: is writable (8 bytes)
```
