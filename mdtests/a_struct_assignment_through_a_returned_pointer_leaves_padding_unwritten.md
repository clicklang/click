# A struct assignment through a returned pointer leaves padding unwritten

`z` is `d + 1`, so the assignment may replace the padding byte `p[9]`.

```c filename=a.c
struct record { char c; int x; };
struct record *id(struct record *d) { return d; }
int f(struct record *d, const struct record *s) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    struct record *z;
    p[9] = 5;
    z = id(d + 1);
    *z = *s;
    r = p[9];
    return r;
}
```

```click
verifying "a.c";
struct record* id(struct record* d) { ensures result == d; }
int32 f(struct record* d, const struct record* s) {
    owns d[0..2];
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
