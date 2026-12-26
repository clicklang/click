# A call through an implied equal pointer leaves padding unwritten

`set` promises only the fields of `*h->q`, which is `*d`, so it may leave `p[1]`
changed.

```c filename=a.c
struct record { char c; int x; };
struct holder { struct record *q; };
void set(struct record *d) { d->c = 1; }
int f(const struct holder *h, const struct holder *g, struct record *d) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    set(h->q);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
void set(struct record *d) { owns d[0..1]; }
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
