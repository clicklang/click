# Padding read through an implied equal pointer is unwritten

`h->q == d` follows from the two stated equalities, and `owns d[0..1]` promises
only the fields, so nothing has written `p[1]`.

```c filename=a.c
struct record { char c; int x; };
struct holder { struct record *q; };
int f(const struct holder *h, const struct holder *g, struct record *d) {
    int r;
    unsigned char *p = (unsigned char *)(void *)(h->q);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
int32 f(const struct holder *h, const struct holder *g, struct record *d) {
    views h[0..1];
    owns d[0..1];
    requires h == g;
    requires g->q == d;
}
```

```expect
fail: read of uninitialized storage
```
