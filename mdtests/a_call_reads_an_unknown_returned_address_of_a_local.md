# A call that reads the returned address of a local learns nothing from it

The pointer reaches `nonnull` through memory. GCC makes it null, so `f`
returns 0 there.

```c filename=t.c
struct t { int *p; };

int nonnull(struct t *s) { return s->p != 0; }

static int *g(void) {
    int v = 3;
    return &v;
}

int f(void) {
    struct t s;
    int *p = g();
    s.p = p;
    return nonnull(&s);
}
```

```click
verifying "t.c";

int32 nonnull(struct t* s) {
    views s->p;
    ensures s->p != 0 implies result == 1;
    ensures s->p == 0 implies result == 0;
}

int32 f() { ensures result == 1; }
```

```expect
fail: `ensures result == 1` failed
```
