# A struct may keep the returned address of a local

Holding a dead pointer is valid C. `f` never uses it, and its contracts say
nothing about it.

```c filename=t.c
struct t { int *p; int n; };

void setn(struct t *s, int n) { s->n = n; }

static int *g(void) {
    int v = 3;
    return &v;
}

int f(void) {
    struct t s;
    int *p = g();
    s.p = p;
    s.n = 4;
    setn(&s, 5);
    return s.n;
}
```

```click
verifying "t.c";

void setn(struct t* s, int32 n) {
    owns s->n;
    ensures s->n == n;
}

int32 f() { ensures result == 5; }
```

```expect
pass
```
