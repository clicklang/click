# Padding written through an implied equal pointer is readable

`z` is `d`, by the two stated equalities, so the write to `z[1]` is one to `p[1]`.

```c filename=a.c
struct record { char c; int x; };
struct holder { struct record *q; };
int f(const struct holder *h, const struct holder *g, struct record *d) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    unsigned char *z = (unsigned char *)(void *)(h->q);
    z[1] = 5;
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
    ensures result == 5;
}
```

```expect
pass
```
