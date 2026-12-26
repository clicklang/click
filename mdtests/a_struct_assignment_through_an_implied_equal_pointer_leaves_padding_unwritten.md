# A struct assignment through an implied equal pointer leaves padding unwritten

No clause says `h->q == d + 1`. It follows from the two that are stated, so the
assignment may replace the padding byte `p[9]`.

```c filename=a.c
struct record { char c; int x; };
struct holder { struct record *q; };
int f(struct holder *h, struct holder *g, struct record *d, const struct record *s) {
    int a;
    int b;
    unsigned char *p = (unsigned char *)(void *)d;
    p[9] = 5;
    *(h->q) = *s;
    a = p[9];
    b = p[9];
    return a == b;
}
```

```click
verifying "a.c";
int32 f(struct holder *h, struct holder *g, struct record *d, const struct record *s) {
    views h[0..1];
    owns d[0..2];
    requires h == g;
    requires g->q == d + 1;
    views s[0..1];
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
