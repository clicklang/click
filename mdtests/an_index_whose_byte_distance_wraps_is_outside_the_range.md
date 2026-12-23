# An index whose byte distance wraps is outside the range

`536870912 * 8` is `2^32`, which is zero in a 32-bit word. The element is 4 GiB
past `p`, not `p[0]`, so owning `p[0..1]` does not permit the write.

```c filename=t.c
void f(long *p, int i) {
    p[i] = 2;
}

int g(void) {
    long a[1];
    a[0] = 1;
    f(a, 536870912);
    return 0;
}
```

```click
verifying "t.c";
void f(int64 *p, int32 i) {
    owns p[0..1];
    requires i == 536870912;
    ensures true;
}

int32 g() {
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
