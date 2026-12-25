# A struct copy at an index past the array is refused

`k == 2` names the element after the last one.

```c filename=a.c
struct pair { int a; int b; };
int f(int k) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[2];
    struct pair *p = a;
    int b = 1;
    *(p + k) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(int32 k) {
    requires 0 <= k and k <= 2;
    ensures result == 1;
}
```

```expect
fail: may write outside `p`
```
