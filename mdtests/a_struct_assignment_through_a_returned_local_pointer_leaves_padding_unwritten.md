# A struct assignment through a returned local pointer leaves padding unwritten

`z` is `a + 1`, so the assignment may replace the padding byte `p[9]`.

```c filename=a.c
struct record { char c; int x; };
struct record *id(struct record *d) { return d; }
int f(const struct record *s) {
    struct record a[2];
    int r;
    unsigned char *p = (unsigned char *)(void *)a;
    struct record *z;
    p[9] = 5;
    z = id(a + 1);
    *z = *s;
    r = p[9];
    return r;
}
```

```click
verifying "a.c";
struct record* id(struct record* d) { ensures result == d; }
int32 f(const struct record* s) {
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
