# A struct copy at a masked index past the array is refused

`i & 3` is an element, but the element after it need not be.

```c filename=a.c
struct pair { int a; int b; };
struct box { int h; struct pair v[3]; int t; };
int f(int i) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[4];
    int b = 1;
    *(a + 1 + (i & 3)) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(int32 i) { ensures result == 1; }
```

```expect
fail: may write outside `a`
```
