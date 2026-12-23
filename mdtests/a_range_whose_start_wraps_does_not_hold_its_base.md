# A range whose start wraps does not hold its base

`b[536870912]` starts 4 GiB past `b`: `536870912 * 8` is `2^32`, which is zero
in a 32-bit word. Viewing that element does not permit reading `*b`.

```c filename=t.c
int f(long *b, int n) {
    void *v = b;
    unsigned char *c = v;
    return *c;
}
```

```click
verifying "t.c";
int32 f(int64 *b, int32 n) {
    views b[n..n + 1];
    requires n == 536870912;
    ensures true;
}
```

```expect
fail: missing resource fact `views ((char *)b)[0]`
```
